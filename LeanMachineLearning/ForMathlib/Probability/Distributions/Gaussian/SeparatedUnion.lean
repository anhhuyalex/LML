/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.RandomField.CanonicalDist
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ExpectedMaximum
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentCopies
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ProcessComparison
import TauCeti.Probability.RandomField.GaussianField.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The maximum of a Gaussian process over separated pieces

Let `G i` be finitely many finite sets of indices of a centred Gaussian process `X`, each in a ball
of radius `δ` about a point `p i`, and let points of different sets be at distance at least `2 δ`.
Then the maximum over the union is at least as large, in expectation, as if the pieces were
independent:

`E max_{⋃ G i} X ≥ E max_i (δ g i + max_{G i} X⁽ⁱ⁾) ≥ δ E max_i g i + min_i E max_{G i} X`,

where the `g i` are independent standard Gaussian variables and the `X⁽ⁱ⁾` are independent copies of
the increments of `X` about `p i`. The first inequality is the Sudakov–Fernique inequality, the
second one is Jensen's inequality given the variables `g i`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.mul_integral_sup'_add_le_integral_sup'_biUnion`: this bound.
* `ProbabilityTheory.IsGaussianProcess.mul_sqrt_log_card_add_le_integral_sup'_biUnion`: the bound
  with `δ √(log |ι|) / 4` as the first term.
* `ProbabilityTheory.IsGaussianProcess.mul_sqrt_log_card_div_eight_le_integral_sup'`: Sudakov's
  inequality, the case of one-point pieces.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Theorem 6.5 and Problem 6.4.
-/

open MeasureTheory Finset
open TauCeti (canonicalDist)

public section

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω T ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ} [Fintype ι]

/-- Independent copies of the increments of `X` about the points `p i`, shifted by independent
Gaussian variables of variance `δ²`. -/
private noncomputable def shiftedCopies (X : T → Ω → ℝ) (p : ι → T) (δ : ℝ) (q : ι × T)
    (z : (ι → ℝ) × (ι → Ω)) : ℝ :=
  δ * z.1 q.1 + (X q.2 (z.2 q.1) - X (p q.1) (z.2 q.1))

variable (p : ι → T) (δ : ℝ)

private lemma isGaussianProcess_shiftedCopies (hX : IsGaussianProcess X P) :
    IsGaussianProcess (shiftedCopies X p δ)
      ((Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => P)) := by
  have hg : IsGaussianProcess (fun (i : ι) (g : ι → ℝ) => g i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    iIndepFun.isGaussianProcess_of_hasGaussianLaw
      (fun i => ⟨(measurable_pi_apply i).aemeasurable, by
        rw [(measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq]
        infer_instance⟩)
      (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id)
  exact (hg.smul fun _ => δ).add_prod
    ((pi_eval fun _ : ι => hX).sub_comp id fun q => (q.1, p q.1)) Prod.fst id

private lemma integral_shiftedCopies (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    (q : ι × T) : ∫ z, shiftedCopies X p δ q z
      ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => P)) = 0 := by
  have := hX.isProbabilityMeasure
  have hint (t : T) : Integrable (X t) P := (hX.hasGaussianLaw_eval t).integrable
  have h1 : Integrable (fun g : ι → ℝ => δ * g q.1) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := q.1) (f := fun x => x)
      IsGaussian.integrable_id).const_mul δ
  have h2 : Integrable (fun ω : ι → Ω => X q.2 (ω q.1) - X (p q.1) (ω q.1))
      (Measure.pi fun _ : ι => P) :=
    integrable_comp_eval (μ := fun _ : ι => P) (i := q.1) (f := fun ω => X q.2 ω - X (p q.1) ω)
      ((hint q.2).sub (hint (p q.1)))
  simp only [shiftedCopies]
  rw [integral_add (h1.comp_fst _) (h2.comp_snd _), integral_fun_fst (fun g : ι → ℝ => δ * g q.1),
    integral_fun_snd fun ω : ι → Ω => X q.2 (ω q.1) - X (p q.1) (ω q.1)]
  rw [integral_const_mul,
    integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (f := fun x => x)
      aestronglyMeasurable_id,
    integral_comp_eval (μ := fun _ : ι => P) (f := fun ω => X q.2 ω - X (p q.1) ω)
      ((hint q.2).sub (hint (p q.1))).aestronglyMeasurable]
  rw [integral_sub (hint q.2) (hint (p q.1)), h0, h0]
  simp

private lemma canonicalDist_sq_eq_variance (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    (s t : T) : canonicalDist X P s t ^ 2 = Var[fun ω => X s ω - X t ω; P] := by
  have := hX.isProbabilityMeasure
  rw [hX.isSecondOrderField.canonicalDist_sq_eq_variance_add, h0, h0]
  rw [sub_self, zero_pow two_ne_zero, add_zero]
  rfl

private lemma canonicalDist_shiftedCopies_le (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) {q r : ι × T} (hq : canonicalDist X P q.2 (p q.1) ≤ δ)
    (hr : canonicalDist X P r.2 (p r.1) ≤ δ)
    (hqr : q.1 ≠ r.1 → 2 * δ ≤ canonicalDist X P q.2 r.2) :
    canonicalDist (shiftedCopies X p δ)
      ((Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => P)) q r ≤
        canonicalDist X P q.2 r.2 := by
  have := hX.isProbabilityMeasure
  have hZ := hX.isGaussianProcess_shiftedCopies p δ
  have hm := hX.integral_shiftedCopies p δ h0
  have hdist := hX.canonicalDist_sq_eq_variance h0
  have hL2 (s t : T) : MemLp (fun ω => X s ω - X t ω) 2 P :=
    (hX.hasGaussianLaw_eval s).memLp_two.sub (hX.hasGaussianLaw_eval t).memLp_two
  refine (sq_le_sq₀ (TauCeti.canonicalDist_nonneg ..) (TauCeti.canonicalDist_nonneg ..)).1 ?_
  rw [hZ.isSecondOrderField.canonicalDist_sq_eq_variance_add, hm, hm]
  rw [sub_self, zero_pow two_ne_zero, add_zero]
  rcases eq_or_ne q.1 r.1 with h | h
  · have h1 : shiftedCopies X p δ q - shiftedCopies X p δ r =
        fun z => (fun ω : ι → Ω => X q.2 (ω q.1) - X r.2 (ω q.1)) z.2 := by
      ext z
      simp only [Pi.sub_apply, shiftedCopies, h]
      ring
    have he := measurePreserving_eval (fun _ : ι => P) q.1
    rw [h1, measurePreserving_snd.variance_fun_comp
      (f := fun ω : ι → Ω => X q.2 (ω q.1) - X r.2 (ω q.1))
      ((hL2 q.2 r.2).comp_measurePreserving he).aemeasurable,
      hdist]
    exact (he.variance_fun_comp (hL2 q.2 r.2).aemeasurable).le
  · have hg : MemLp (fun x : ℝ => δ * x) 2 (gaussianReal 0 1) :=
      (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).const_mul δ
    have he (i : ι) := measurePreserving_eval (fun _ : ι => P) i
    have hγ (i : ι) := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
    have h1 : shiftedCopies X p δ q - shiftedCopies X p δ r = fun z =>
        (fun g : ι → ℝ => δ * g q.1 - δ * g r.1) z.1 +
          (fun ω : ι → Ω => (X q.2 (ω q.1) - X (p q.1) (ω q.1)) -
            (X r.2 (ω r.1) - X (p r.1) (ω r.1))) z.2 := by
      ext z
      simp only [Pi.sub_apply, shiftedCopies]
      ring
    have hvar : Var[fun x : ℝ => δ * x; gaussianReal 0 1] = δ ^ 2 := by
      rw [variance_const_mul, variance_fun_id_gaussianReal]
      simp
    have h2 : MemLp (fun g : ι → ℝ => δ * g q.1 - δ * g r.1) 2
        (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      (hg.comp_measurePreserving (hγ q.1)).sub (hg.comp_measurePreserving (hγ r.1))
    have h3 : MemLp (fun ω : ι → Ω => (X q.2 (ω q.1) - X (p q.1) (ω q.1)) -
        (X r.2 (ω r.1) - X (p r.1) (ω r.1))) 2 (Measure.pi fun _ : ι => P) :=
      ((hL2 q.2 (p q.1)).comp_measurePreserving (he q.1)).sub
        ((hL2 r.2 (p r.1)).comp_measurePreserving (he r.1))
    rw [h1, variance_add_prod h2 h3, variance_sub_eval_pi h hg hg,
      variance_sub_eval_pi (P := fun _ : ι => P) h (hL2 q.2 (p q.1)) (hL2 r.2 (p r.1))]
    rw [hvar, ← hdist, ← hdist]
    linarith only [pow_le_pow_left₀ (TauCeti.canonicalDist_nonneg ..) hq 2,
      pow_le_pow_left₀ (TauCeti.canonicalDist_nonneg ..) hr 2,
      pow_le_pow_left₀ (by positivity) (hqr h) 2]

/-- Jensen's inequality for the independent copies, for fixed values of the Gaussian variables. -/
private lemma mul_sup'_add_le_integral_sup'_shiftedCopies [Nonempty ι]
    (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0) {G : ι → Finset T}
    (hG : ∀ i, (G i).Nonempty) (p : ι → T) {δ m : ℝ}
    (hm : ∀ i, m ≤ ∫ ω, (G i).sup' (hG i) (fun t => X t ω) ∂P) {F : Finset (ι × T)}
    (hF : F.Nonempty) (hGF : ∀ q : ι × T, q.2 ∈ G q.1 → q ∈ F) (g : ι → ℝ)
    (hg : Integrable (fun ω => F.sup' hF fun q => shiftedCopies X p δ q (g, ω))
      (Measure.pi fun _ : ι => P)) :
    δ * univ.sup' univ_nonempty g + m ≤
      ∫ ω, F.sup' hF (fun q => shiftedCopies X p δ q (g, ω)) ∂(Measure.pi fun _ : ι => P) := by
  have := hX.isProbabilityMeasure
  have hint (t : T) : Integrable (X t) P := (hX.hasGaussianLaw_eval t).integrable
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty g
  have hM : Integrable (fun ω => (G i).sup' (hG i) fun t => X t ω - X (p i) ω) P :=
    integrable_finset_sup' (hG i) fun t _ => (hint t).sub (hint (p i))
  have h1 : m ≤ ∫ ω : ι → Ω, (G i).sup' (hG i) (fun t => X t (ω i) - X (p i) (ω i))
      ∂(Measure.pi fun _ : ι => P) := by
    rw [integral_comp_eval (μ := fun _ : ι => P)
      (f := fun ω => (G i).sup' (hG i) fun t => X t ω - X (p i) ω) hM.aestronglyMeasurable,
      integral_sup'_sub_of_integral_eq_zero (hG i) (fun t _ => hint t) (hint (p i)) (h0 (p i))]
    exact hm i
  have hM' := integrable_comp_eval (μ := fun _ : ι => P) (i := i) hM
  calc _ ≤ ∫ ω : ι → Ω, (δ * g i +
        (G i).sup' (hG i) fun t => X t (ω i) - X (p i) (ω i)) ∂(Measure.pi fun _ : ι => P) := by
        rw [integral_add (integrable_const _) hM', hi]
        simpa using h1
    _ ≤ _ := integral_mono ((integrable_const _).add hM') hg fun ω => by
        obtain ⟨t, ht, hts⟩ := (G i).exists_mem_eq_sup' (hG i) fun t => X t (ω i) - X (p i) (ω i)
        simp only [hts]
        exact le_sup' (fun q => shiftedCopies X p δ q (g, ω)) (hGF (i, t) ht)

/-- **The maximum of a centred Gaussian process over separated pieces** (van Handel, Problem 6.4).
Let the finite sets `G i` be contained in balls of radius `δ` about points `p i`, let points of
different sets have distance at least `2 δ`, and let `E max_{G i} X ≥ m` for all `i`. Then
`E max_{⋃ G i} X ≥ δ E max_i g i + m` for independent standard Gaussian variables `g i`. -/
theorem mul_integral_sup'_add_le_integral_sup'_biUnion [Nonempty ι] [DecidableEq T]
    (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0) {G : ι → Finset T}
    (hG : ∀ i, (G i).Nonempty) (p : ι → T) {δ m : ℝ} (hδ : 0 ≤ δ)
    (hGp : ∀ i, ∀ t ∈ G i, canonicalDist X P t (p i) ≤ δ)
    (hsep : ∀ i j, i ≠ j → ∀ s ∈ G i, ∀ t ∈ G j, 2 * δ ≤ canonicalDist X P s t)
    (hm : ∀ i, m ≤ ∫ ω, (G i).sup' (hG i) (fun t => X t ω) ∂P) :
    δ * ∫ g : ι → ℝ, univ.sup' univ_nonempty g ∂(Measure.pi fun _ => gaussianReal 0 1) + m ≤
      ∫ ω, (univ.biUnion G).sup' (univ_nonempty.biUnion fun i _ => hG i) (fun t => X t ω) ∂P := by
  classical
  have := hX.isProbabilityMeasure
  have hint (t : T) : Integrable (X t) P := (hX.hasGaussianLaw_eval t).integrable
  set F : Finset (ι × T) := univ.biUnion fun i => (G i).image (i, ·) with hF
  have hFmem {q : ι × T} : q ∈ F ↔ q.2 ∈ G q.1 := by
    obtain ⟨i, t⟩ := q
    simp [hF]
  have hFne : F.Nonempty := univ_nonempty.biUnion fun i _ => (hG i).image _
  set γ : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1 with hγ
  set Q : Measure (ι → Ω) := Measure.pi fun _ => P with hQ
  have hZ : IsGaussianProcess (shiftedCopies X p δ) (γ.prod Q) :=
    hX.isGaussianProcess_shiftedCopies p δ
  have hZint : Integrable (fun z => F.sup' hFne fun q => shiftedCopies X p δ q z) (γ.prod Q) :=
    integrable_finset_sup' hFne fun q _ => (hZ.hasGaussianLaw_eval q).integrable
  have hcoord (i : ι) : Integrable (fun g : ι → ℝ => g i) γ :=
    integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun x => x)
      IsGaussian.integrable_id
  have hsupint : Integrable (fun g : ι → ℝ => univ.sup' univ_nonempty g) γ :=
    integrable_finset_sup' univ_nonempty fun i _ => hcoord i
  have hinner (g : ι → ℝ) (hg : Integrable (fun ω => F.sup' hFne fun q =>
      shiftedCopies X p δ q (g, ω)) Q) : δ * univ.sup' univ_nonempty g + m ≤
        ∫ ω, F.sup' hFne (fun q => shiftedCopies X p δ q (g, ω)) ∂Q :=
    hX.mul_sup'_add_le_integral_sup'_shiftedCopies h0 hG p hm hFne (fun _ => hFmem.2) g hg
  calc _ = ∫ g, (δ * univ.sup' univ_nonempty g + m) ∂γ := by
        rw [integral_add (hsupint.const_mul δ) (integrable_const m), integral_const_mul]
        simp
    _ ≤ ∫ g, ∫ ω, F.sup' hFne (fun q => shiftedCopies X p δ q (g, ω)) ∂Q ∂γ :=
        integral_mono_ae ((hsupint.const_mul δ).add (integrable_const m)) hZint.integral_prod_left
          (hZint.prod_right_ae.mono hinner)
    _ = ∫ z, F.sup' hFne (fun q => shiftedCopies X p δ q z) ∂γ.prod Q :=
        (integral_prod _ hZint).symm
    _ ≤ ∫ ω, F.sup' hFne (fun q => X q.2 ω) ∂P :=
        hZ.integral_sup'_le_of_canonicalDist_le (Y := fun q => X q.2) (hX.comp_right Prod.snd)
          (hX.integral_shiftedCopies p δ h0) (fun q => h0 q.2) hFne fun q hq r hr => by
            refine le_of_le_of_eq ?_ (by simp only [TauCeti.canonicalDist_def] :
              canonicalDist X P q.2 r.2 = canonicalDist (fun q : ι × T => X q.2) P q r)
            exact hX.canonicalDist_shiftedCopies_le p h0 hδ (hGp _ _ (hFmem.1 hq))
              (hGp _ _ (hFmem.1 hr)) fun h => hsep _ _ h _ (hFmem.1 hq) _ (hFmem.1 hr)
    _ ≤ _ := integral_mono (integrable_finset_sup' _ fun q _ => hint q.2)
        (integrable_finset_sup' _ fun t _ => hint t) fun ω => sup'_le _ _ fun q hq =>
          le_sup' (fun t => X t ω) (mem_biUnion.2 ⟨q.1, mem_univ _, hFmem.1 hq⟩)

/-- The bound `mul_integral_sup'_add_le_integral_sup'_biUnion` for separated pieces, with
`E max_i g i ≥ √(log |ι|) / 4` inserted. -/
theorem mul_sqrt_log_card_add_le_integral_sup'_biUnion [Nonempty ι] [DecidableEq T]
    (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0) {G : ι → Finset T}
    (hG : ∀ i, (G i).Nonempty) (p : ι → T) {δ m : ℝ} (hδ : 0 ≤ δ)
    (hGp : ∀ i, ∀ t ∈ G i, canonicalDist X P t (p i) ≤ δ)
    (hsep : ∀ i j, i ≠ j → ∀ s ∈ G i, ∀ t ∈ G j, 2 * δ ≤ canonicalDist X P s t)
    (hm : ∀ i, m ≤ ∫ ω, (G i).sup' (hG i) (fun t => X t ω) ∂P) :
    δ / 4 * √(Real.log (Fintype.card ι)) + m ≤
      ∫ ω, (univ.biUnion G).sup' (univ_nonempty.biUnion fun i _ => hG i) (fun t => X t ω) ∂P := by
  have h : √(Real.log (Fintype.card ι)) / 4 ≤ ∫ g : ι → ℝ, univ.sup' univ_nonempty g
      ∂(Measure.pi fun _ => gaussianReal 0 1) :=
    (iIndepFun_pi (X := fun _ x => x)
      fun _ => aemeasurable_id).sqrt_log_card_div_four_le_integral_sup'
        fun i => (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).hasLaw
  linarith [mul_le_mul_of_nonneg_left h hδ,
    hX.mul_integral_sup'_add_le_integral_sup'_biUnion h0 hG p hδ hGp hsep hm]

omit [Fintype ι] in
/-- **Sudakov's inequality** (van Handel, Theorem 6.5) with the constant `1 / 8`: if the points of a
finite set `F` have mutual distance at least `ε`, then `E max_F X ≥ ε √(log |F|) / 8`. This is the
bound for separated pieces which consist of one point each. Tau Ceti's
`ProbabilityTheory.IsGaussianProcess.sudakov_minoration` has the constant `1 / 156`. -/
theorem mul_sqrt_log_card_div_eight_le_integral_sup' (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) {F : Finset T} (hF : F.Nonempty) {ε : ℝ}
    (hsep : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → ε ≤ canonicalDist X P s t) :
    ε * √(Real.log F.card) / 8 ≤ ∫ ω, F.sup' hF (fun t => X t ω) ∂P := by
  classical
  have : Nonempty F := hF.to_subtype
  have h := hX.mul_sqrt_log_card_add_le_integral_sup'_biUnion h0
    (G := fun s : F => {(s : T)}) (fun s => singleton_nonempty _) (fun s : F => (s : T))
    (δ := max ε 0 / 2) (m := 0) (by positivity)
    (fun s t ht => by
      rw [mem_singleton.1 ht, TauCeti.canonicalDist_self]
      positivity)
    (fun s t hst u hu v hv => by
      rw [mem_singleton.1 hu, mem_singleton.1 hv, mul_div_cancel₀ _ two_ne_zero]
      exact max_le (hsep s s.property t t.property (Subtype.coe_injective.ne hst))
        (TauCeti.canonicalDist_nonneg ..))
    fun s => by simp [h0]
  have hU : (univ : Finset F).biUnion (fun s => {(s : T)}) = F := by
    ext t
    simp
  simp only [hU, Fintype.card_coe, add_zero] at h
  refine le_trans ?_ h
  have h2 := mul_le_mul_of_nonneg_right (le_max_left ε 0) (Real.sqrt_nonneg (Real.log F.card))
  linarith

end ProbabilityTheory.IsGaussianProcess

end

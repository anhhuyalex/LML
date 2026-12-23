/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudFreshTerm
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
import TauCeti.Probability.ProductMeasure

/-!
# The free energy of the interpolation at `t = 0`: decoupled sites

At `t = 0` of the Franz-Leone interpolation (6.122) the clause counts have mean `0` and the field
counts mean `γ`, so the system is a collection of `N` independent one-spin systems with Hamiltonian
`-∑_{j ≤ r} U_j(ε)`, `r ~ Po(γ)`. Hence `φ(0) = N · V` with

`V = E_r E_y log ∑_ε exp ∑_{j < r} u(y_j)(ε)`,

`siteFreeEnergy`, which is `log 2 + E log ⟨Av ℰ_r⟩_X` of Talagrand's proof of Theorem 6.5.1 when
`u = U` is the `X`-average of `θ` (Exercise 6.5.2).

## Main declarations

* `SpinGlasses.siteFreeEnergy`: the free energy `V` of one site.
* `SpinGlasses.integral_log_sum_exp_cloudEnergy_zero`: `φ(0) = N V`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.5, proof of
  Theorem 6.5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal Nat

namespace SpinGlasses

variable {Λc ι S T : Type*} [Fintype Λc] [Fintype ι] [DecidableEq ι] [Fintype S] [Nonempty S]
  [MeasurableSpace T]

/-- **The free energy of one decoupled site:** `E_r E_y log ∑_ε exp ∑_{j < r} u(y_j)(ε)` for
`r ~ Po(γ)` and `y` i.i.d. with law `ν`. -/
noncomputable def siteFreeEnergy (ν : Measure T) (u : T → S → ℝ) (γ : ℝ≥0) : ℝ :=
  ∫ r, ∫ y, log (∑ s, exp (∑ j ∈ range r, u (y j) s)) ∂Measure.infinitePi (fun _ : ℕ => ν)
    ∂poissonMeasure γ

omit [MeasurableSpace T] in
/-- If no clause carries a term, the partition function factorizes over the sites. -/
theorem log_sum_exp_cloudEnergy_eq_sum (g : Λc ⊕ ι → T → (ι → S) → ℝ) (u : T → S → ℝ)
    (hg : ∀ (i : ι) x σ, g (Sum.inr i) x σ = u x (σ i)) (n : Λc ⊕ ι → ℕ)
    (hn : ∀ c, n (Sum.inl c) = 0) (τ : (Λc ⊕ ι) × ℕ → T) :
    log (∑ σ, exp (cloudEnergy (fun b j (τ : (Λc ⊕ ι) × ℕ → T) => g b (τ (b, j))) n τ σ)) =
      ∑ i, log (∑ s, exp (∑ j ∈ range (n (Sum.inr i)), u (τ (Sum.inr i, j)) s)) := by
  have hE : ∀ σ : ι → S, cloudEnergy (fun b j (τ : (Λc ⊕ ι) × ℕ → T) => g b (τ (b, j))) n τ σ =
      ∑ i, ∑ j ∈ range (n (Sum.inr i)), u (τ (Sum.inr i, j)) (σ i) := fun σ => by
    simp only [cloudEnergy, Fintype.sum_sum_type, hn, range_zero, sum_empty, sum_const_zero,
      zero_add, hg]
  simp_rw [hE, Real.exp_sum]
  have h := Finset.prod_univ_sum (fun _ : ι => (univ : Finset S)) fun i s =>
    ∏ j ∈ range (n (Sum.inr i)), exp (u (τ (Sum.inr i, j)) s)
  rw [Fintype.piFinset_univ] at h
  rw [← h, Real.log_prod]
  intro i _
  exact (sum_pos (fun s _ => prod_pos fun j _ => exp_pos _) univ_nonempty).ne'

section OneSite

variable (ν : Measure T) [IsProbabilityMeasure ν] (u : T → S → ℝ)
  (hum : ∀ s, Measurable fun x => u x s) (hu : Integrable (fun x => ∑ s, |u x s|) ν)

omit [MeasurableSpace T] [IsProbabilityMeasure ν] in
/-- One-site partition function of the first `r` field terms. -/
theorem abs_log_sum_exp_range_le (r : ℕ) (y : ℕ → T) :
    |log (∑ s, exp (∑ j ∈ range r, u (y j) s))| ≤
      log (Fintype.card S) + ∑ j ∈ range r, ∑ s, |u (y j) s| :=
  abs_log_sum_exp_le_of_forall _ fun s =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      single_le_sum (f := fun s' => |u (y j) s'|) (fun _ _ => abs_nonneg _) (mem_univ s))

include hum hu in
/-- For fixed `r` the one-site log-partition function is integrable in the marks. -/
theorem integrable_log_sum_exp_range (r : ℕ) :
    Integrable (fun y : ℕ → T => log (∑ s, exp (∑ j ∈ range r, u (y j) s)))
      (Measure.infinitePi fun _ : ℕ => ν) := by
  have hcoord : ∀ j : ℕ, Integrable (fun y : ℕ → T => ∑ s, |u (y j) s|)
      (Measure.infinitePi fun _ : ℕ => ν) := fun j =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).integrable_comp_of_integrable hu
  have hg : Integrable (fun y : ℕ → T => log (Fintype.card S) +
      ∑ j ∈ range r, ∑ s, |u (y j) s|) (Measure.infinitePi fun _ : ℕ => ν) :=
    (integrable_const _).add (integrable_finsetSum _ fun j _ => hcoord j)
  refine Integrable.mono' hg ?_ (ae_of_all _ fun y => ?_)
  · exact (Real.measurable_log.comp (Finset.measurable_sum _ fun s _ =>
      Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ =>
        (hum s).comp (measurable_pi_apply j)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact abs_log_sum_exp_range_le u r y

include hum hu in
/-- The expected one-site log-partition function for `r` terms grows at most linearly in
`r`. -/
theorem abs_integral_log_sum_exp_range_le (r : ℕ) :
    |∫ y, log (∑ s, exp (∑ j ∈ range r, u (y j) s)) ∂Measure.infinitePi (fun _ : ℕ => ν)| ≤
      log (Fintype.card S) + r * ∫ x, ∑ s, |u x s| ∂ν := by
  have hcoord : ∀ j : ℕ, Integrable (fun y : ℕ → T => ∑ s, |u (y j) s|)
      (Measure.infinitePi fun _ : ℕ => ν) := fun j =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).integrable_comp_of_integrable hu
  have hint : Integrable (fun y : ℕ → T => log (Fintype.card S) +
      ∑ j ∈ range r, ∑ s, |u (y j) s|) (Measure.infinitePi fun _ : ℕ => ν) :=
    (integrable_const (log (Fintype.card S))).add
      (integrable_finsetSum (range r) fun j _ => hcoord j)
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (integrable_log_sum_exp_range ν u hum hu r).abs hint fun y =>
    abs_log_sum_exp_range_le u r y).trans ?_
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hcoord j),
    integral_finsetSum _ fun j _ => hcoord j]
  simp only [integral_const, probReal_univ, one_smul]
  refine add_le_add le_rfl (le_of_eq ?_)
  have : ∀ j : ℕ, ∫ y : ℕ → T, ∑ s, |u (y j) s| ∂Measure.infinitePi (fun _ : ℕ => ν) =
      ∫ x, ∑ s, |u x s| ∂ν := fun j => by
    have h := integral_map (μ := Measure.infinitePi fun _ : ℕ => ν)
      (measurable_pi_apply j).aemeasurable
      (f := fun x => ∑ s, |u x s|) (Finset.measurable_sum _ fun s _ =>
        continuous_abs.measurable.comp (hum s)).aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at h
    exact h.symm
  simp [this]

include hum hu in
/-- The one-site free energy for `r` field terms is integrable in the Poisson number `r`. -/
theorem integrable_integral_log_sum_exp_range (γ : ℝ≥0) :
    Integrable (fun r : ℕ => ∫ y, log (∑ s, exp (∑ j ∈ range r, u (y j) s))
      ∂Measure.infinitePi (fun _ : ℕ => ν)) (poissonMeasure γ) := by
  refine Integrable.mono' ((integrable_const (log (Fintype.card S))).add
    ((integrable_natCast_poissonMeasure γ).mul_const (∫ x, ∑ s, |u x s| ∂ν)))
    Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs]
  exact abs_integral_log_sum_exp_range_le ν u hum hu r

end OneSite


section Zero

variable (ν : Measure T) [IsProbabilityMeasure ν] (u : T → S → ℝ)
  (hum : ∀ s, Measurable fun x => u x s) (hu : Integrable (fun x => ∑ s, |u x s|) ν)

include hum hu in
/-- **`φ(0) = N V`: at `t = 0` the sites decouple.** If the clause counts have mean `0` and the
field counts mean `γ`, then `E log Z` is `N` times the free energy of one site. No hypothesis
on the clause terms is needed: they carry no term almost surely. -/
theorem integral_log_sum_exp_cloudEnergy_zero (g : Λc ⊕ ι → T → (ι → S) → ℝ)
    (hg : ∀ (i : ι) x σ, g (Sum.inr i) x σ = u x (σ i)) {γ : ℝ}
    (c : Λc ⊕ ι → ℝ) :
    ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy
          (fun b j (τ : (Λc ⊕ ι) × ℕ → T) => g b (τ (b, j))) n τ σ))
        ∂Measure.infinitePi (fun _ : (Λc ⊕ ι) × ℕ => ν)
        ∂Measure.pi (fun a : Λc ⊕ ι => poissonMeasure
          (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a + 0 * c a).toNNReal) =
      Fintype.card ι * siteFreeEnergy ν u γ.toNNReal := by
  set P := Measure.infinitePi (fun _ : (Λc ⊕ ι) × ℕ => ν) with hP
  set pn := Measure.pi (fun a : Λc ⊕ ι => poissonMeasure
    (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a + 0 * c a).toNNReal) with hpn
  set L : ℕ → (ℕ → T) → ℝ := fun r y => log (∑ s, exp (∑ j ∈ range r, u (y j) s)) with hL
  set H : ℕ → ℝ := fun r => ∫ y, L r y ∂Measure.infinitePi (fun _ : ℕ => ν) with hH
  have hn0 : ∀ᵐ n ∂pn, ∀ c : Λc, n (Sum.inl c) = 0 :=
    ae_all_iff.2 fun c' => HasLaw.ae_eq_zero_of_poisson_zero
      ⟨(measurable_pi_apply _).aemeasurable, by
        rw [(measurePreserving_eval (fun a : Λc ⊕ ι => poissonMeasure
          (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a + 0 * c a).toNNReal)
          (Sum.inl c')).map_eq]
        simp⟩
  have hinj : ∀ i : ι, Function.Injective fun j : ℕ => ((Sum.inr i : Λc ⊕ ι), j) := fun i a b h =>
    (Prod.mk.inj h).2
  have hmp : ∀ i : ι, MeasurePreserving (fun (τ : (Λc ⊕ ι) × ℕ → T) (j : ℕ) => τ (Sum.inr i, j))
      P (Measure.infinitePi (fun _ : ℕ => ν)) := fun i =>
    TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ν) (hinj i)
  have hLint : ∀ (i : ι) (r : ℕ), Integrable (fun τ : (Λc ⊕ ι) × ℕ → T =>
      L r (fun j => τ (Sum.inr i, j))) P := fun i r =>
    (hmp i).integrable_comp_of_integrable (integrable_log_sum_exp_range ν u hum hu r)
  have hLmeas : ∀ r : ℕ, Measurable (L r) := fun r =>
    Real.measurable_log.comp (Finset.measurable_sum _ fun s _ => Real.measurable_exp.comp
      (Finset.measurable_sum _ fun j _ => (hum s).comp (measurable_pi_apply j)))
  have hLH : ∀ (i : ι) (r : ℕ), ∫ τ, L r (fun j => τ (Sum.inr i, j)) ∂P = H r := fun i r => by
    have h := integral_map (μ := P) (hmp i).measurable.aemeasurable
      (f := L r) (hLmeas r).aestronglyMeasurable
    rw [(hmp i).map_eq] at h
    exact h.symm
  have hpt : ∀ᵐ n ∂pn, ∫ τ, log (∑ σ, exp (cloudEnergy
      (fun b j (τ : (Λc ⊕ ι) × ℕ → T) => g b (τ (b, j))) n τ σ)) ∂P =
        ∑ i, H (n (Sum.inr i)) := hn0.mono fun n hn => by
    rw [integral_congr_ae (ae_of_all _ fun τ => log_sum_exp_cloudEnergy_eq_sum g u hg n hn τ),
      integral_finsetSum _ fun i _ => hLint i _]
    exact sum_congr rfl fun i _ => hLH i _
  rw [integral_congr_ae hpt]
  have hHint : Integrable H (poissonMeasure γ.toNNReal) :=
    integrable_integral_log_sum_exp_range ν u hum hu γ.toNNReal
  have hmpn : ∀ i : ι, MeasurePreserving (fun n : Λc ⊕ ι → ℕ => n (Sum.inr i)) pn
      (poissonMeasure γ.toNNReal) := fun i =>
    ⟨measurable_pi_apply _, ((measurePreserving_eval (fun a : Λc ⊕ ι => poissonMeasure
      (Sum.elim (fun _ => (0 : ℝ)) (fun _ => γ) a + 0 * c a).toNNReal) (Sum.inr i)).map_eq).trans
        (by simp)⟩
  have hHn : ∀ i : ι, Integrable (fun n : Λc ⊕ ι → ℕ => H (n (Sum.inr i))) pn := fun i =>
    (hmpn i).integrable_comp_of_integrable hHint
  rw [integral_finsetSum _ fun i _ => hHn i]
  have hV : ∀ i : ι, ∫ n, H (n (Sum.inr i)) ∂pn = siteFreeEnergy ν u γ.toNNReal := fun i => by
    have h := integral_map (μ := pn) (hmpn i).measurable.aemeasurable
      (f := H) Measurable.of_discrete.aestronglyMeasurable
    rw [(hmpn i).map_eq] at h
    exact h.symm
  simp [hV]

end Zero

end SpinGlasses

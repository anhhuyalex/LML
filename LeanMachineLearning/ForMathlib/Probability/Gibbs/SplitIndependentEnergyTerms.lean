/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSumSplit
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergySplitting
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableIntegral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import LeanMachineLearning.ForMathlib.Order.FunctionMax
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum

/-!
# Splitting off independent terms of a random Gibbs energy

Let the energy of a configuration `s` of a finite set be `∑ a, u s (x a) + H t s`, a sum of terms
of independent samples `x a` of a law `ρ`, indexed by a finite set `ι`, plus a term of an
independent variable `t`. Split `ι` into two blocks, `φ : κ₁ ⊕ κ₂ ≃ ι`. Then the averages of the
replicas under this random Gibbs measure are the averages under the Gibbs measure of the terms of
the first block, tilted by the terms of the second block, and averaged over both blocks. The
tilt brings the normalizing factor `(∫ exp (∑ j, u s (ω j)))⁻¹ ^ n` for `n` replicas.

For the perceptron with `M + 2` patterns, this writes the Gibbs measure as the Gibbs measure with
`M` patterns reweighted by the fields of the last two patterns (the cavity method in the number of
patterns).

## Main declarations

* `ProbabilityTheory.integral_pi_count_tilted_sum_split_eq`: the identity for replica averages.
* `ProbabilityTheory.integral_log_sum_exp_sum_split_sub`: the increment of the mean of `log ∑ exp`
  for a block of independent terms is the mean of the logarithm of a Gibbs average.
* `ProbabilityTheory.integral_log_sum_exp_succ_sub`,
  `ProbabilityTheory.abs_integral_log_sum_exp_succ_sub_le`: the case of one term, and the bound of
  the increment for a bounded term.
* `ProbabilityTheory.integral_max_sum_add_le_integral_max_sum`: a block of independent terms
  increases the mean of the largest energy by at least their means.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {X T S : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace S]
  [Nonempty S] [DiscreteMeasurableSpace S]

/-- **Splitting off a block of independent terms of a random Gibbs energy.** The energy of `s` is a
sum of terms `u s (x a)` of independent samples `x a` of `ρ`, `a ∈ ι`, plus a term `H t s` of an
independent `t`. For a split `φ : κ₁ ⊕ κ₂ ≃ ι`, the replica averages under this Gibbs measure are
the replica averages under the Gibbs measure of the terms in `κ₁`, tilted by the terms in `κ₂` and
averaged over them. The replicas are indexed by a finite type, and the bounded observable `Y` may
depend on the samples of the terms in `κ₂`. -/
theorem integral_pi_count_tilted_sum_split_eq [Finite S] {ι κ₁ κ₂ R : Type*} [Fintype ι]
    [Fintype κ₁] [Fintype κ₂] [Fintype R] (φ : κ₁ ⊕ κ₂ ≃ ι) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (τ : Measure T) [IsProbabilityMeasure τ] {u : S → X → ℝ} (hu : ∀ s, Measurable (u s))
    {H : T → S → ℝ}
    (hH : ∀ s, Measurable fun t => H t s) {Y : (κ₂ → X) → (R → S) → ℝ}
    (hY : ∀ σ, Measurable fun ω => Y ω σ) {K : ℝ} (hK : ∀ ω σ, |Y ω σ| ≤ K) :
    ∫ b, ∫ σ, Y (fun j => b.1 (φ (Sum.inr j))) σ ∂Measure.pi (fun _ =>
        (Measure.count : Measure S).tilted fun s => ∑ a, u s (b.1 a) + H b.2 s)
        ∂((Measure.pi fun _ : ι => ρ).prod τ) =
      ∫ b, ∫ ω, (∫ s, Real.exp (∑ j, u s (ω j)) ∂(Measure.count : Measure S).tilted
          fun s => ∑ a, u s (b.1 a) + H b.2 s)⁻¹ ^ Fintype.card R *
        ∫ σ, Y ω σ * ∏ k, Real.exp (∑ j, u (σ k) (ω j)) ∂Measure.pi (fun _ =>
          (Measure.count : Measure S).tilted fun s => ∑ a, u s (b.1 a) + H b.2 s)
        ∂(Measure.pi fun _ : κ₂ => ρ) ∂((Measure.pi fun _ : κ₁ => ρ).prod τ) := by
  have := Fintype.ofFinite S
  set E : (κ₁ → X) × T → S → ℝ := fun b s => ∑ a, u s (b.1 a) + H b.2 s
  set V : (κ₂ → X) → S → ℝ := fun ω s => ∑ j, u s (ω j)
  set Φ : ((κ₁ → X) × T) × (κ₂ → X) → ℝ := fun p => ∫ σ, Y p.2 σ ∂Measure.pi
    (fun _ => (Measure.count : Measure S).tilted fun s => E p.1 s + V p.2 s)
  have hΘ := measurePreserving_pi_sum_split_prod φ (fun _ => ρ) τ
  have hG : Measurable fun p : ((κ₁ → X) × T) × (κ₂ → X) =>
      Measure.pi fun _ : R => (Measure.count : Measure S).tilted fun s => E p.1 s + V p.2 s :=
    Measure.measurable_pi_family fun _ => (measurable_count_tilted _ fun s => by
      simp only [E, V]; fun_prop)
  have hΦ : StronglyMeasurable Φ := StronglyMeasurable.integral_of_measurable hG
    (measurable_from_prod_countable_left
      (f := fun w : (((κ₁ → X) × T) × (κ₂ → X)) × (R → S) => Y w.1.2 w.2)
      fun σ => (hY σ).comp measurable_snd).stronglyMeasurable
  have hΦb (p : ((κ₁ → X) × T) × (κ₂ → X)) : ‖Φ p‖ ≤ K :=
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun σ => hK _ σ)).trans_eq (by simp)
  have hsplit (b : (ι → X) × T) : (fun s => ∑ a, u s (b.1 a) + H b.2 s) =
      fun s => E (fun i => b.1 (φ (Sum.inl i)), b.2) s + V (fun j => b.1 (φ (Sum.inr j))) s := by
    funext s
    simp only [E, V, ← φ.sum_comp, Fintype.sum_sum_type]
    ring
  simp_rw [hsplit]
  refine (integral_map hΘ.measurable.aemeasurable hΦ.aestronglyMeasurable).symm.trans ?_
  rw [hΘ.map_eq, integral_prod _ (Integrable.of_bound hΦ.aestronglyMeasurable _
    (ae_of_all _ hΦb))]
  refine integral_congr_ae (ae_of_all _ fun b => integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only [Φ]
  rw [integral_pi_tilted_add_eq_div Integrable.of_finite]
  simp only [V, Real.exp_sum, div_eq_inv_mul, inv_pow]
  rfl

variable [Fintype S]

/-- **The increment of the free energy for a block of independent terms.** In the setting of
`integral_pi_count_tilted_sum_split_eq`, the mean of `log ∑ exp` of the energy with the terms in
`ι = κ₁ ⊔ κ₂` minus the same mean for the terms in `κ₁` is the mean of the logarithm of the Gibbs
average of `exp (∑ j, u s (ω j))` over the block `κ₂`. -/
theorem integral_log_sum_exp_sum_split_sub {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁]
    [Fintype κ₂] (φ : κ₁ ⊕ κ₂ ≃ ι) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (τ : Measure T) [IsProbabilityMeasure τ] {u : S → X → ℝ} (hu : ∀ s, Integrable (u s) ρ)
    {H : T → S → ℝ} (hH : ∀ s, Integrable (fun t => H t s) τ) :
    ∫ b, Real.log (∑ s, Real.exp (∑ a, u s (b.1 a) + H b.2 s))
        ∂((Measure.pi fun _ : ι => ρ).prod τ) -
      ∫ b, Real.log (∑ s, Real.exp (∑ a, u s (b.1 a) + H b.2 s))
        ∂((Measure.pi fun _ : κ₁ => ρ).prod τ) =
      ∫ b, ∫ ω, Real.log (∫ s, Real.exp (∑ j, u s (ω j)) ∂(Measure.count : Measure S).tilted
          fun s => ∑ a, u s (b.1 a) + H b.2 s)
        ∂(Measure.pi fun _ : κ₂ => ρ) ∂((Measure.pi fun _ : κ₁ => ρ).prod τ) := by
  have hE₁ (s : S) : Integrable (fun b : (κ₁ → X) × T => ∑ a, u s (b.1 a) + H b.2 s)
      ((Measure.pi fun _ : κ₁ => ρ).prod τ) :=
    ((integrable_sum_comp_eval fun _ => hu s).comp_fst τ).add ((hH s).comp_snd _)
  have hE₂ (s : S) : Integrable (fun x : κ₂ → X => ∑ a, u s (x a)) (Measure.pi fun _ => ρ) :=
    integrable_sum_comp_eval fun _ => hu s
  have h := (integral_log_sum_exp_add_prod_eq (E := Unit) hE₁ fun x => hE₂ x.1).2
  simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton] at h
  have hΘ := measurePreserving_pi_sum_split_prod φ (fun _ => ρ) τ
  rw [sub_eq_iff_eq_add', ← h, ← hΘ.map_eq, integral_map hΘ.measurable.aemeasurable
    (hΘ.map_eq ▸ (integrable_log_sum_exp fun s =>
      ((hE₁ s).comp_fst _).add ((hE₂ s).comp_snd _)).aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all _ fun b => congrArg Real.log
    (Finset.sum_congr rfl fun s _ => congrArg Real.exp ?_))
  dsimp only
  rw [← φ.sum_comp, Fintype.sum_sum_type, add_right_comm]

/-- **One more independent term in the free energy.** The increment of the mean of `log ∑ exp` for
one more independent term is the mean of `log ⟨exp (u s x)⟩` for a fresh sample `x`, where `⟨·⟩` is
the Gibbs average before the term is added. -/
theorem integral_log_sum_exp_succ_sub (M : ℕ) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (τ : Measure T) [IsProbabilityMeasure τ] {u : S → X → ℝ} (hu : ∀ s, Integrable (u s) ρ)
    {H : T → S → ℝ} (hH : ∀ s, Integrable (fun t => H t s) τ) :
    ∫ b, Real.log (∑ s, Real.exp (∑ a, u s (b.1 a) + H b.2 s))
        ∂((Measure.pi fun _ : Fin (M + 1) => ρ).prod τ) -
      ∫ b, Real.log (∑ s, Real.exp (∑ a, u s (b.1 a) + H b.2 s))
        ∂((Measure.pi fun _ : Fin M => ρ).prod τ) =
      ∫ b, ∫ x, Real.log (∫ s, Real.exp (u s x) ∂(Measure.count : Measure S).tilted
          fun s => ∑ a, u s (b.1 a) + H b.2 s) ∂ρ ∂((Measure.pi fun _ : Fin M => ρ).prod τ) := by
  rw [integral_log_sum_exp_sum_split_sub finSumFinEquiv ρ τ hu hH]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  simp only [Fin.sum_univ_one]
  exact integral_pi_unique (ι := Fin 1) ρ fun x =>
    Real.log (∫ s, Real.exp (u s x) ∂(Measure.count : Measure S).tilted
      fun s => ∑ a, u s (b.1 a) + H b.2 s)

/-- One more independent term that is at most `B` in absolute value changes the mean of
`log ∑ exp` by at most `B`. -/
theorem abs_integral_log_sum_exp_succ_sub_le (M : ℕ) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (τ : Measure T) [IsProbabilityMeasure τ] {u : S → X → ℝ} (hu : ∀ s, Measurable (u s)) {B : ℝ}
    (hB : ∀ s x, |u s x| ≤ B) {H : T → S → ℝ} (hH : ∀ s, Integrable (fun t => H t s) τ) :
    |∫ b, Real.log (∑ s, Real.exp (∑ a, u s (b.1 a) + H b.2 s))
        ∂((Measure.pi fun _ : Fin (M + 1) => ρ).prod τ) -
      ∫ b, Real.log (∑ s, Real.exp (∑ a, u s (b.1 a) + H b.2 s))
        ∂((Measure.pi fun _ : Fin M => ρ).prod τ)| ≤ B := by
  rw [integral_log_sum_exp_succ_sub M ρ τ (fun s => .of_bound (hu s).aestronglyMeasurable B
    (ae_of_all _ (hB s))) hH]
  exact abs_integral_integral_le_of_forall_abs_le _ (fun _ => ρ) _ fun b x =>
    abs_log_integral_exp_le_of_ae_abs_le (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun s => hB s x)

/-- `m` more independent terms that are at most `B` in absolute value change the mean of `log ∑ exp`
by at most `m B`. The additional energy `h` is not random. -/
theorem abs_integral_log_sum_exp_add_terms_sub_le (M m : ℕ) (ρ : Measure X) [IsProbabilityMeasure ρ]
    {u : S → X → ℝ} (hu : ∀ s, Measurable (u s)) {B : ℝ} (hB : ∀ s x, |u s x| ≤ B) (h : S → ℝ) :
    |∫ b, Real.log (∑ s, Real.exp (∑ a, u s (b a) + h s)) ∂(Measure.pi fun _ : Fin (M + m) => ρ) -
      ∫ b, Real.log (∑ s, Real.exp (∑ a, u s (b a) + h s)) ∂(Measure.pi fun _ : Fin M => ρ)| ≤
        m * B := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := abs_integral_log_sum_exp_succ_sub_le (M + m) ρ (Measure.dirac ()) hu hB
      (H := fun _ => h) fun _ => integrable_const _
    have h2 (n : ℕ) := integral_fun_fst (μ := Measure.pi fun _ : Fin n => ρ)
      (ν := Measure.dirac ()) fun b => Real.log (∑ s, Real.exp (∑ a, u s (b a) + h s))
    simp only [probReal_univ, one_smul] at h2
    rw [h2, h2] at h1
    refine (abs_sub_le _ _ _).trans ((add_le_add h1 ih).trans_eq ?_)
    push_cast
    ring

omit [MeasurableSpace X] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- **More independent terms increase the mean of the largest energy** by at least their smallest
means: if the means of the terms of the block `κ₂` are at least `c`, then the block adds at least
`|κ₂| c`. The samples may have different spaces and laws. -/
theorem integral_max_sum_add_le_integral_max_sum {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁]
    [Fintype κ₂] (φ : κ₁ ⊕ κ₂ ≃ ι) {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {μ : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (μ i)] {u : ∀ i, S → Y i → ℝ}
    (hu : ∀ i s, Integrable (u i s) (μ i)) {c : ℝ}
    (hc : ∀ j s, c ≤ ∫ y, u (φ (Sum.inr j)) s y ∂μ (φ (Sum.inr j))) :
    ∫ x, Function.max (fun s => ∑ i, u (φ (Sum.inl i)) s (x i))
        ∂(Measure.pi fun i => μ (φ (Sum.inl i))) + Fintype.card κ₂ * c ≤
      ∫ x, Function.max (fun s => ∑ i, u i s (x i)) ∂Measure.pi μ := by
  have hΘ := measurePreserving_pi_sum_split φ μ
  have h1 (s : S) := integrable_sum_comp_eval fun i => hu (φ (Sum.inl i)) s
  have h2 (s : S) := integrable_sum_comp_eval fun j => hu (φ (Sum.inr j)) s
  refine (integral_max_add_le_integral_max_prod h1 h2 fun s => ?_).trans_eq ?_
  · rw [integral_sum_comp_eval fun j => hu (φ (Sum.inr j)) s, ← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.card_nsmul_le_sum _ _ _ fun j _ => hc j s
  · rw [← hΘ.map_eq, integral_map hΘ.measurable.aemeasurable (hΘ.map_eq ▸ (integrable_max fun s =>
      ((h1 s).comp_fst _).add ((h2 s).comp_snd _)).aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun x => congrArg Function.max (funext fun s => ?_))
    simp only [Pi.add_apply, ← φ.sum_comp, Fintype.sum_sum_type]

end ProbabilityTheory

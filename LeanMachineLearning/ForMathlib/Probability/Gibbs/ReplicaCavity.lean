/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CavityPath
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The cavity derivative for a replica Gibbs average

`Gibbs/CavityPath.lean` differentiates the expected Gibbs average of one observable `f` on a
single base space. Here the observable is a function `F` of `|R|` replicas, and the replica
bookkeeping of Eq. (1.376) is carried out: the base space is `Option (Option R) → α` (the old
replicas `some (some a)` and two fresh ones `some none` and `none`), the energy is summed over
all replicas, and the covariance `⟨Y_k X_l⟩ - ⟨Y_k⟩⟨X_l⟩` is rewritten by
`integral_replica_cov_identity` as a combination of averages over `|R| + 1` replicas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped BigOperators

namespace MeasureTheory

variable {α K Ks R : Type*} [MeasurableSpace α] [Fintype K] [Fintype Ks] [Fintype R]
  {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]

omit [NeZero μ] in
/-- A product of Gibbs laws with a linear energy is the Gibbs law on the replicas whose features are
the sums over the replicas. -/
theorem pi_tilted_linear_sum_elim {ι : Type*} [Fintype ι] {D : α → ℝ} {X : K → α → ℝ}
    {Xs : Ks → α → ℝ} (hD : Measurable D) (hX : ∀ k, Measurable (X k))
    (hXs : ∀ j, Measurable (Xs j)) (z : K ⊕ Ks → ℝ) :
    (Measure.pi fun _ : ι => μ).tilted (fun σ => ∑ i, D (σ i) + ∑ l, z l *
        Sum.elim (fun k σ => ∑ i, X k (σ i)) (fun j σ => ∑ i, Xs j (σ i)) l σ) =
      Measure.pi fun _ : ι => μ.tilted fun a => D a + ∑ k, z (.inl k) * X k a +
        ∑ j, z (.inr j) * Xs j a := by
  have hm : Measurable fun a =>
      D a + ∑ k, z (.inl k) * X k a + ∑ j, z (.inr j) * Xs j a :=
    (hD.add (Finset.measurable_sum _ fun k _ =>
    (hX k).const_mul _)).add (Finset.measurable_sum _ fun j _ => (hXs j).const_mul _)
  rw [Measure.pi_tilted _ fun _ => hm.aemeasurable]
  congr 1
  funext σ
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum,
    Finset.sum_add_distrib, add_assoc]
  rw [Finset.sum_comm (s := (Finset.univ : Finset K)),
    Finset.sum_comm (s := (Finset.univ : Finset Ks))]

omit [Fintype K] [Fintype Ks] in
/-- The sum over the replicas of a measurable function is measurable. -/
private theorem measurable_sum_comp_eval {ι : Type*} [Fintype ι] {g : α → ℝ} (hg : Measurable g) :
    Measurable fun σ : ι → α => ∑ i, g (σ i) :=
  Finset.measurable_sum _ fun i _ => hg.comp (measurable_pi_apply i)

omit [MeasurableSpace α] in
/-- The replica combination `F · (∑ₐ h(σᵃ) - |R| h(σ^{n+1}))` is bounded when `F` and `h` are. -/
private theorem abs_mul_replica_combination_le {F : (R → α) → ℝ} {h : α → ℝ} {M B : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M) (hhb : ∀ a, |h a| ≤ B) (τ : Option R → α) :
    |(F fun a => τ (some a)) * (∑ a, h (τ (some a)) - Fintype.card R * h (τ none))| ≤
      M * (Fintype.card R * B + Fintype.card R * B) := by
  refine abs_mul_le_mul_of_abs_le (hFb _) ((abs_sub _ _).trans (add_le_add
    (Finset.abs_sum_le_card_mul_of_abs_le _ fun a => hhb _) ?_))
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (hhb _) (Nat.cast_nonneg _)

/-- **The cavity derivative of a replica Gibbs average** (Proposition 1.12.4, before the
overlap algebra). For `F` a bounded measurable function of the replicas `R` and the Gibbs measure
`ν_{r,ω} = μ.tilted (D + ∑ₖ sₖ(r) Zₖ(ω) Xₖ + ∑ⱼ cⱼ(r) X'ⱼ)` of the energy, the derivative of
`r ↦ 𝔼 ⟨F⟩_{r}` is the Gaussian covariance sum of the single-replica statement, with `Yₖ` the
replica combination `F · (∑ₐ Xₖ(σᵃ) - |R| Xₖ(σ^{n+1}))`, and covariances rewritten over the
replicas `Option R`. -/
theorem hasDerivAt_integral_gibbs_replica_cavity_path {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : α → ℝ} {X : K → α → ℝ} {Xs : Ks → α → ℝ}
    {F : (R → α) → ℝ} {Eb B M : ℝ}
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hXs : ∀ j, Measurable (Xs j))
    (hF : Measurable F)
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hXsb : ∀ j a, |Xs j a| ≤ B)
    (hFb : ∀ σ, |F σ| ≤ M)
    {Z : K → Ω → ℝ} (hZ : HasGaussianLaw (fun ω k => Z k ω) P)
    (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0)
    {s s' : K → ℝ → ℝ} {c c' : Ks → ℝ → ℝ} {t δ C : ℝ} (hδ : 0 < δ)
    (hs : ∀ k, ∀ r ∈ Metric.ball t δ, HasDerivAt (s k) (s' k r) r)
    (hc : ∀ j, ∀ r ∈ Metric.ball t δ, HasDerivAt (c j) (c' j r) r)
    (hsC : ∀ k, ∀ r ∈ Metric.ball t δ, |s' k r| ≤ C)
    (hcC : ∀ j, ∀ r ∈ Metric.ball t δ, |c' j r| ≤ C) :
    HasDerivAt (fun r => ∫ ω, ∫ σ : R → α, F σ ∂(Measure.pi fun _ : R => μ.tilted
        fun a => D a + ∑ k, s k r * Z k ω * X k a + ∑ j, c j r * Xs j a) ∂P)
      (∑ k, ∑ l, s' k t * s l t * (∫ ω, Z k ω * Z l ω ∂P) * ∫ ω,
          ∫ σ : Option (Option R) → α, (F fun a => σ (some (some a))) *
              (∑ a, X k (σ (some (some a))) - Fintype.card R * X k (σ (some none))) *
            (∑ o : Option R, X l (σ (some o)) - (Fintype.card R + 1) * X l (σ none))
            ∂(Measure.pi fun _ : Option (Option R) => μ.tilted
              fun a => D a + ∑ k', s k' t * Z k' ω * X k' a + ∑ j', c j' t * Xs j' a) ∂P +
        ∑ j, c' j t * ∫ ω,
          ∫ σ : Option (Option R) → α, (F fun a => σ (some (some a))) *
              (∑ o : Option R, Xs j (σ (some o)) - (Fintype.card R + 1) * Xs j (σ none))
            ∂(Measure.pi fun _ : Option (Option R) => μ.tilted
              fun a => D a + ∑ k', s k' t * Z k' ω * X k' a + ∑ j', c j' t * Xs j' a) ∂P) t := by
  have := hZ.isProbabilityMeasure
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hFb fun _ => a₀)
  have hFm : Measurable fun τ : Option R → α => F fun a => τ (some a) := hF.comp (by fun_prop)
  have hHm (k : K) : Measurable fun τ : Option R → α => (F fun a => τ (some a)) *
      (∑ a, X k (τ (some a)) - Fintype.card R * X k (τ none)) :=
    hFm.mul ((Finset.measurable_sum _ fun a _ => (hX k).comp (measurable_pi_apply _)).sub
      (((hX k).comp (measurable_pi_apply _)).const_mul _))
  have hs' : Measurable fun (σ : Option (Option R) → α) (o : Option R) => σ (some o) := by fun_prop
  have h := hasDerivAt_integral_gibbs_cavity_path
    (μ := Measure.pi fun _ : Option (Option R) => μ) (D := fun σ => ∑ i, D (σ i))
    (X := fun k σ => ∑ i, X k (σ i)) (Xs := fun j σ => ∑ i, Xs j (σ i))
    (B := Fintype.card (Option (Option R)) * B)
    (f := fun σ => F fun a => σ (some (some a)))
    (Y := fun k σ => (F fun a => σ (some (some a))) *
      (∑ a, X k (σ (some (some a))) - Fintype.card R * X k (σ (some none))))
    (measurable_sum_comp_eval hD) (fun k => measurable_sum_comp_eval (hX k))
    (fun j => measurable_sum_comp_eval (hXs j)) (hFm.comp hs') (fun k => (hHm k).comp hs')
    (fun σ => Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hDb (σ i))
    (fun k σ => Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hXb k (σ i))
    (fun j σ => Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hXsb j (σ i))
    (fun σ => hFb _) (fun k σ => abs_mul_replica_combination_le hFb (hXb k) fun o => σ (some o))
    (fun k z => by
      rw [pi_tilted_linear_sum_elim hD hX hXs]
      exact integral_replica_combination_eq_cov _ F (X k) hF hFb (hX k) (hXb k))
    hZ hmean hδ hs hc hsC hcC
  simp only [pi_tilted_linear_sum_elim hD hX hXs, Sum.elim_inl, Sum.elim_inr] at h
  have hprob (r : ℝ) (ω : Ω) : IsProbabilityMeasure (μ.tilted
      fun a => D a + ∑ k, s k r * Z k ω * X k a + ∑ j, c j r * Xs j a) := by
    refine isProbabilityMeasure_tilted ?_
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc] using
      integrable_exp_linear (μ := μ) (X := Sum.elim X Xs) hD (Sum.forall.2 ⟨hX, hXs⟩) hDb
        (Sum.forall.2 ⟨hXb, hXsb⟩) (Sum.elim (fun k => s k r * Z k ω) fun j => c j r)
  have hFR (ν : Measure α) [IsProbabilityMeasure ν] :
      ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) ∂(Measure.pi fun _ => ν) =
        ∫ ρ : R → α, F ρ ∂(Measure.pi fun _ => ν) :=
    integral_pi_comp_injective ν (ρ := fun a : R => some (some a))
      ((Option.some_injective _).comp (Option.some_injective _)) F hF.aestronglyMeasurable
  simp only [hFR] at h
  refine h.congr_deriv (congrArg₂ _ ?_ ?_)
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [← integral_replica_cov_identity' _ _ (X l) (hHm k)
      (abs_mul_replica_combination_le hFb (hXb k)) (hX l) (hXb l)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← integral_replica_cov_identity' _ _ (Xs j) hFm (fun _ => hFb _) (hXs j) (hXsb j),
      hFR]

/-- **Continuity of the expected replica Gibbs average along an interpolation.**  If the
coefficients `sₖ`, `cⱼ` are continuous then
`r ↦ 𝔼 ⟨F⟩_r` is continuous (no differentiability of the coefficients is needed, so this covers the
endpoints of the cavity path where `√t` and `√(1 - t)` are not differentiable). -/
theorem continuous_integral_gibbs_replica_path {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {D : α → ℝ} {X : K → α → ℝ} {Xs : Ks → α → ℝ}
    {F : (R → α) → ℝ} {Eb B M : ℝ}
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hXs : ∀ j, Measurable (Xs j))
    (hF : Measurable F)
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hXsb : ∀ j a, |Xs j a| ≤ B)
    (hFb : ∀ σ, |F σ| ≤ M) {Z : K → Ω → ℝ} (hZm : ∀ k, AEMeasurable (Z k) P)
    {s : K → ℝ → ℝ} {c : Ks → ℝ → ℝ} (hs : ∀ k, Continuous (s k)) (hc : ∀ j, Continuous (c j)) :
    Continuous (fun r => ∫ ω, ∫ σ : R → α, F σ ∂(Measure.pi fun _ : R => μ.tilted
        fun a => D a + ∑ k, s k r * Z k ω * X k a + ∑ j, c j r * Xs j a) ∂P) := by
  have hcont := continuous_integral_tilted_linear (μ := Measure.pi fun _ : R => μ)
    (D := fun σ => ∑ i, D (σ i)) (B := Fintype.card R * B)
    (X := Sum.elim (fun k σ => ∑ i, X k (σ i)) fun j σ => ∑ i, Xs j (σ i))
    (measurable_sum_comp_eval hD)
    (Sum.forall.2 ⟨fun k => measurable_sum_comp_eval (hX k),
      fun j => measurable_sum_comp_eval (hXs j)⟩) hF
    (fun σ => Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hDb (σ i))
    (Sum.forall.2 ⟨fun k σ => Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hXb k (σ i),
      fun j σ => Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hXsb j (σ i)⟩) hFb
  simp only [pi_tilted_linear_sum_elim hD hX hXs] at hcont
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  have hz (ω : Ω) : Continuous fun r => Sum.elim (fun k => s k r * Z k ω) fun j => c j r :=
    continuous_pi (Sum.forall.2 ⟨fun k => (hs k).mul continuous_const, hc⟩)
  have hm (r : ℝ) := hcont.measurable.comp_aemeasurable (aemeasurable_cavity_path
    (aemeasurable_pi_iff.2 hZm) (fun k => s k r) fun j => c j r)
  have hcz (ω : Ω) := hcont.comp (hz ω)
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at hm hcz
  exact continuous_of_dominated (bound := fun _ => M) (fun r => (hm r).aestronglyMeasurable)
    (fun r => ae_of_all _ fun ω => norm_integral_le_of_forall_norm_le
      ((abs_nonneg _).trans (hFb fun _ => a₀)) hFb) (integrable_const M) (ae_of_all _ hcz)

end MeasureTheory

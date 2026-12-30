/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoAtTopOfRatio
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.ProductMeasure

/-!
# The strong law of large numbers for conditionally i.i.d. sequences

Let `a ~ μ` be a parameter and `(c i)_i` an i.i.d. sequence with law `ν`, independent of `a`.  For
a measurable `Ψ` with values in a separable real Banach space, the averages
`n⁻¹ • ∑_{i<n} Ψ a (c i)` converge almost surely to the conditional
mean `∫ Ψ a c dν` (`ProbabilityTheory.ae_tendsto_mean_prod_infinitePi`): Etemadi's law
(`ProbabilityTheory.strong_law_ae`) for each fixed `a`, and Fubini.  This is the form used for
exchangeable arrays whose rows are conditionally independent given a random environment.

Consequently one deterministic sequence `c` approximates `∫ Ψ a dν` for almost every `a`
(`ProbabilityTheory.exists_seq_ae_tendsto_smul_sum`).

For an i.i.d. sequence and a fixed observable this is the classical law
(`ProbabilityTheory.ae_tendsto_mean_infinitePi`;
`ProbabilityTheory.ae_tendsto_inv_smul_sum_infinitePi` for observables valued in a Banach space).
For an i.i.d. family indexed by a general set
`J`, the analogous conclusion holds for the averages of a fixed function of *blocks* `σ ∘ f i` of
the family along pairwise disjoint blocks `f i : F → J`
(`ProbabilityTheory.ae_tendsto_mean_infinitePi_blocks`, and
`ProbabilityTheory.ae_tendsto_mean_prod_infinitePi_blocks` with a random parameter).

If `M / N → α` and `N → ∞`, then sums of `M` terms divided by `N` converge to `α` times the limit of
the averages (`ProbabilityTheory.tendsto_sum_range_div_of_tendsto_div`). So the proportions of the
values of an i.i.d. sequence in a countable space converge for almost every sequence, for all values
at once (`ProbabilityTheory.ae_forall_tendsto_card_filter_div`).
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology

namespace ProbabilityTheory

variable {A C : Type*} [MeasurableSpace A] [MeasurableSpace C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Strong law of large numbers for an i.i.d. sequence**, for an observable valued in a real
Banach space.  For `σ ~ ν^{⊗ℕ}` and an integrable observable `g`, the averages
`n⁻¹ • ∑_{i<n} g (σ i)` converge to `∫ g dν` almost surely. -/
theorem ae_tendsto_inv_smul_sum_infinitePi [CompleteSpace E]
    (ν : Measure C) [IsProbabilityMeasure ν] {g : C → E} (hg : Measurable g)
    (hint : Integrable g ν) :
    ∀ᵐ σ ∂(Measure.infinitePi fun _ : ℕ => ν),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, g (σ i)) atTop (𝓝 (∫ c, g c ∂ν)) := by
  have hlaw : ∀ i : ℕ, HasLaw (fun σ : ℕ → C => g (σ i)) (ν.map g)
      (Measure.infinitePi fun _ : ℕ => ν) := fun i =>
    (hasLaw_map hg.aemeasurable).comp (hasLaw_eval_infinitePi (fun _ : ℕ => ν) i)
  have hindep := iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ c => g c) fun _ => hg
  have hev := hasLaw_eval_infinitePi (fun _ : ℕ => ν) 0
  have h := strong_law_ae (μ := Measure.infinitePi fun _ : ℕ => ν)
    (fun i (σ : ℕ → C) => g (σ i)) (hev.integrable_comp hint)
    (fun i j hij => hindep.indepFun hij) fun i => (hlaw i).identDistrib (hlaw 0)
  have hint0 : ∫ σ : ℕ → C, g (σ 0) ∂(Measure.infinitePi fun _ : ℕ => ν) = ∫ c, g c ∂ν :=
    hev.integral_comp hint.1
  rwa [hint0] at h

/-- **Strong law of large numbers for an i.i.d. sequence.**  For `σ ~ ν^{⊗ℕ}` and an integrable
observable `g`, the averages `n⁻¹ ∑_{i<n} g (σ i)` converge to `∫ g dν` almost surely. See
`ae_tendsto_inv_smul_sum_infinitePi` for observables valued in a Banach space. -/
theorem ae_tendsto_mean_infinitePi (ν : Measure C) [IsProbabilityMeasure ν] {g : C → ℝ}
    (hg : Measurable g) (hint : Integrable g ν) :
    ∀ᵐ σ ∂(Measure.infinitePi fun _ : ℕ => ν),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, g (σ i)) atTop (𝓝 (∫ c, g c ∂ν)) := by
  simpa only [smul_eq_mul] using ae_tendsto_inv_smul_sum_infinitePi ν hg hint

/-- **Partial sums of a proportional number of terms.** If the averages of `g` converge to `L`,
`N → ∞` and `M / N → α`, where `α = 0` is allowed, then the sum of the first `M` terms of `g`,
divided by `N`, converges to `α L`. -/
theorem tendsto_sum_range_div_of_tendsto_div {ι : Type*} {l : Filter ι} {g : ℕ → ℝ} {L : ℝ}
    (hg : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ range n, g j) atTop (𝓝 L)) {N M : ι → ℕ}
    (hN : Tendsto N l atTop) {α : ℝ} (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) :
    Tendsto (fun i => (∑ j ∈ range (M i), g j) / N i) l (𝓝 (α * L)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have he (i : ι) : (∑ j ∈ range (M i), g j) / N i =
      M i / N i * ((M i : ℝ)⁻¹ * ∑ j ∈ range (M i), g j) := by
    rcases eq_or_ne (M i) 0 with h | h
    · simp [h]
    · field_simp
  simp only [he]
  rcases (ge_of_tendsto' hα fun i => by positivity : 0 ≤ α).eq_or_lt with rfl | hpos
  · obtain ⟨C, hC⟩ := hg.norm.bddAbove_range
    rw [zero_mul]
    exact hα.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨C, fun i => hC ⟨M i, rfl⟩⟩)
  · exact hα.mul (hg.comp (hN.atTop_of_tendsto_natCast_div hpos hα))

/-- **The proportions of the types.** For almost every i.i.d. sequence `σ` with the law `ν` on a
countable space, the number of `b < M` with `σ b = t`, divided by `N`, converges to `α ν {t}` for
every `t`, along all sequences with `N → ∞` and `M / N → α`. -/
theorem ae_forall_tendsto_card_filter_div [Countable C] [MeasurableSingletonClass C]
    [DecidableEq C] (ν : Measure C) [IsProbabilityMeasure ν] {ι : Type*} {l : Filter ι}
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) :
    ∀ᵐ σ ∂(Measure.infinitePi fun _ : ℕ => ν), ∀ t, Tendsto (fun i =>
      ((univ.filter fun b : Fin (M i) => σ b = t).card : ℝ) / N i) l (𝓝 (α * ν.real {t})) := by
  refine ae_all_iff.2 fun t => ?_
  have hm : Measurable (Set.indicator {t} (1 : C → ℝ)) :=
    measurable_one.indicator (measurableSet_singleton t)
  filter_upwards [ae_tendsto_mean_infinitePi ν hm
    ((integrable_const 1).indicator (measurableSet_singleton t))] with σ hσ
  rw [integral_indicator_one (measurableSet_singleton t)] at hσ
  refine (tendsto_sum_range_div_of_tendsto_div hσ hN hα).congr fun i => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => Set.indicator {t} (1 : C → ℝ) (σ j)),
    Finset.card_filter]
  simp [Set.indicator_apply]

/-- **From almost every parameter to the product measure.**  Let `e i : B → Y` be measurable and let
`Ψ` be jointly measurable.  If for almost every `a` the averages `n⁻¹ • ∑_{i<n} Ψ a (e i b)`
converge to `∫ Ψ a dρ` for almost every `b`, then they converge for almost every `(a, b)`. -/
theorem ae_prod_tendsto_mean_of_ae_ae [SecondCountableTopology E] {A B Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y] (μ : Measure A)
    (Q : Measure B) [SFinite Q] (ρ : Measure Y) [SFinite ρ] {Ψ : A → Y → E}
    (hΨ : Measurable (Function.uncurry Ψ)) {e : ℕ → B → Y} (he : ∀ i, Measurable (e i))
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂Q, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, Ψ a (e i b)) atTop
      (𝓝 (∫ y, Ψ a y ∂ρ))) :
    ∀ᵐ z ∂(μ.prod Q), Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, Ψ z.1 (e i z.2)) atTop
      (𝓝 (∫ y, Ψ z.1 y ∂ρ)) :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun
    (fun _ => measurable_const.smul (Finset.measurable_sum _ fun i _ =>
      hΨ.comp (measurable_fst.prodMk ((he i).comp measurable_snd))))
    (hΨ.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst))).2 h

/-- **Strong law of large numbers, mixture form.**  If `Ψ a` is `ν`-integrable for almost every
`a ~ μ`, then for `(a, c) ~ μ ⊗ ν^{⊗ℕ}` the averages `n⁻¹ ∑_{i<n} Ψ a (c i)` converge to
`∫ Ψ a dν` almost surely. -/
theorem ae_tendsto_mean_prod_infinitePi [CompleteSpace E] [SecondCountableTopology E]
    (μ : Measure A) (ν : Measure C) [IsProbabilityMeasure ν] {Ψ : A → C → E}
    (hΨ : Measurable (Function.uncurry Ψ))
    (hint : ∀ᵐ a ∂μ, Integrable (Ψ a) ν) :
    ∀ᵐ z ∂(μ.prod (Measure.infinitePi fun _ : ℕ => ν)),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, Ψ z.1 (z.2 i)) atTop
        (𝓝 (∫ c, Ψ z.1 c ∂ν)) := by
  refine ae_prod_tendsto_mean_of_ae_ae μ (Measure.infinitePi fun _ : ℕ => ν) ν hΨ
    (e := fun i c => c i) (fun i => measurable_pi_apply i) ?_
  filter_upwards [hint] with a ha
  exact ae_tendsto_inv_smul_sum_infinitePi ν (hΨ.comp measurable_prodMk_left) ha

/-- **Deterministic sample points for a parametric integral.**  Let `ν` be a finite nonzero measure
and let `Ψ a` be `ν`-integrable for almost every `a`.  There is one sequence `c` such that the
normalized sums `(ν(C) / n) ∑_{i<n} Ψ a (c i)` converge to `∫ Ψ a dν` for almost every `a`: almost
every i.i.d. sequence with law `ν / ν(C)` has this property, by the strong law of large numbers. -/
theorem exists_seq_ae_tendsto_smul_sum [CompleteSpace E] [SecondCountableTopology E]
    (μ : Measure A) [SFinite μ] (ν : Measure C) [IsFiniteMeasure ν] [NeZero ν] {Ψ : A → C → E}
    (hΨ : Measurable (Function.uncurry Ψ)) (hint : ∀ᵐ a ∂μ, Integrable (Ψ a) ν) :
    ∃ c : ℕ → C, ∀ᵐ a ∂μ,
      Tendsto (fun n : ℕ => (ν.real Set.univ / n) • ∑ i ∈ range n, Ψ a (c i)) atTop
        (𝓝 (∫ c, Ψ a c ∂ν)) := by
  set ρ : Measure C := (ν Set.univ)⁻¹ • ν with hρ
  have h := (Measure.measurePreserving_swap (μ := Measure.infinitePi fun _ : ℕ => ρ)
    (ν := μ)).quasiMeasurePreserving.ae (ae_tendsto_mean_prod_infinitePi μ ρ hΨ
      (hint.mono fun a ha => ha.smul_measure (by simp [NeZero.ne ν])))
  obtain ⟨c, hc⟩ := (Measure.ae_ae_of_ae_prod h).exists
  have hM : ν.real Set.univ ≠ 0 := measureReal_univ_pos.ne'
  refine ⟨c, hc.mono fun a ha => ?_⟩
  have h2 := ha.const_smul (ν.real Set.univ)
  simp only [Prod.fst_swap, Prod.snd_swap, hρ, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, smul_inv_smul₀ hM, smul_smul, ← div_eq_mul_inv] at h2
  exact h2

/-- **Strong law of large numbers along disjoint blocks of an i.i.d. family.**  Let `σ` be an
i.i.d. family indexed by `J` and `f i : F → J` injective maps with pairwise disjoint ranges.  For
`Φ` integrable against the law `ν^{⊗F}` of one block, `n⁻¹ ∑_{i<n} Φ (σ ∘ f i)` converges almost
surely to `∫ Φ d(ν^{⊗F})`. -/
theorem ae_tendsto_mean_infinitePi_blocks [CompleteSpace E] [SecondCountableTopology E]
    {J F : Type*} [Fintype F] (ν : Measure C) [IsProbabilityMeasure ν] {f : ℕ → F → J}
    (hf : ∀ i, Function.Injective (f i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)))
    {Φ : (F → C) → E} (hΦ : Measurable Φ) (hint : Integrable Φ (Measure.pi fun _ : F => ν)) :
    ∀ᵐ σ ∂(Measure.infinitePi fun _ : J => ν),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, Φ (fun a => σ (f i a))) atTop
        (𝓝 (∫ y, Φ y ∂(Measure.pi fun _ : F => ν))) := by
  have hres : ∀ i, MeasurePreserving (fun (σ : J → C) (a : F) => σ (f i a))
      (Measure.infinitePi fun _ : J => ν) (Measure.pi fun _ : F => ν) := fun i =>
    Measure.measurePreserving_restrict_infinitePi ν (hf i)
  have hlaw : ∀ i, HasLaw (fun σ : J → C => Φ fun a => σ (f i a))
      ((Measure.pi fun _ : F => ν).map Φ) (Measure.infinitePi fun _ : J => ν) := fun i =>
    (hasLaw_map hΦ.aemeasurable).comp (hres i).hasLaw
  have hindep : ∀ i j, i ≠ j → IndepFun (fun σ : J → C => Φ fun a => σ (f i a))
      (fun σ : J → C => Φ fun a => σ (f j a)) (Measure.infinitePi fun _ : J => ν) :=
    fun i j hij => ((iIndepFun_infinitePi (P := fun _ : J => ν) (X := fun _ x => x)
      fun _ => measurable_id).indepFun_precomp_of_disjoint_range measurable_pi_apply
        (hdisj i j hij)).comp hΦ hΦ
  have h := strong_law_ae (μ := Measure.infinitePi fun _ : J => ν)
    (fun i (σ : J → C) => Φ fun a => σ (f i a)) ((hres 0).hasLaw.integrable_comp hint)
    (fun i j hij => hindep i j hij) fun i => (hlaw i).identDistrib (hlaw 0)
  have h0 : ∫ σ : J → C, Φ (fun a => σ (f 0 a)) ∂(Measure.infinitePi fun _ : J => ν) =
      ∫ y, Φ y ∂(Measure.pi fun _ : F => ν) :=
    (hres 0).hasLaw.integral_comp hΦ.aestronglyMeasurable
  rwa [h0] at h

/-- **Averages of a nonintegrable nonnegative block function tend to infinity.**  In the setting of
`ae_tendsto_mean_infinitePi_blocks`, if `Φ ≥ 0` is not integrable then
`n⁻¹ ∑_{i<n} Φ (σ ∘ f i) → ∞` almost surely: truncate `Φ` at `M`, apply the strong law, and let
`M → ∞` (monotone convergence). -/
theorem ae_tendsto_atTop_mean_infinitePi_blocks {J C F : Type*} [Fintype F] [MeasurableSpace C]
    (ν : Measure C) [IsProbabilityMeasure ν] {f : ℕ → F → J} (hf : ∀ i, Function.Injective (f i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j))) {Φ : (F → C) → ℝ}
    (hΦ : Measurable Φ) (hnn : ∀ y, 0 ≤ Φ y) (hint : ¬ Integrable Φ (Measure.pi fun _ : F => ν)) :
    ∀ᵐ σ ∂(Measure.infinitePi fun _ : J => ν),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, Φ (fun a => σ (f i a))) atTop atTop := by
  set π := Measure.pi fun _ : F => ν with hπ
  have hΦM : ∀ M : ℕ, Measurable fun y => min (Φ y) M := fun M => hΦ.min measurable_const
  have hΦMi : ∀ M : ℕ, Integrable (fun y => min (Φ y) M) π := fun M =>
    Integrable.of_bound (hΦM M).aestronglyMeasurable M (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (le_min (hnn y) M.cast_nonneg)]; exact min_le_right _ _)
  have hall := ae_all_iff.2 fun M : ℕ => ae_tendsto_mean_infinitePi_blocks ν hf hdisj (hΦM M)
    (hΦMi M)
  simp only [smul_eq_mul] at hall
  -- the truncated integrals are unbounded
  have hunb : ∀ K : ℝ, ∃ M : ℕ, K < ∫ y, min (Φ y) M ∂π := by
    intro K
    by_contra hK
    push Not at hK
    refine hint ?_
    have hle : ∀ M : ℕ, ∫⁻ y, ENNReal.ofReal (min (Φ y) M) ∂π ≤
        ENNReal.ofReal (max K 0) := fun M => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hΦMi M)
        (Filter.Eventually.of_forall fun y => le_min (hnn y) M.cast_nonneg)]
      exact ENNReal.ofReal_le_ofReal ((hK M).trans (le_max_left _ _))
    have hsup : ∀ y, ENNReal.ofReal (Φ y) = ⨆ M : ℕ, ENNReal.ofReal (min (Φ y) M) := fun y => by
      refine le_antisymm ?_ (iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨M, hM⟩ := exists_nat_ge (Φ y)
      exact le_iSup_of_le M (by rw [min_eq_left hM])
    have hmono : Monotone fun (M : ℕ) y => ENNReal.ofReal (min (Φ y) M) := fun M N hMN y =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hMN))
    have hfin : ∫⁻ y, ENNReal.ofReal (Φ y) ∂π ≠ ⊤ := by
      simp_rw [hsup]
      rw [lintegral_iSup (f := fun (M : ℕ) y => ENNReal.ofReal (min (Φ y) (M : ℝ)))
        (fun M => ENNReal.measurable_ofReal.comp (hΦM M)) hmono]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le hle)
    exact (lintegral_ofReal_ne_top_iff_integrable hΦ.aestronglyMeasurable
      (Filter.Eventually.of_forall hnn)).1 hfin
  filter_upwards [hall] with σ hσ
  refine Filter.tendsto_atTop.2 fun K => ?_
  obtain ⟨M, hM⟩ := hunb (K + 1)
  filter_upwards [(hσ M).eventually_const_lt hM] with n hn
  have h1 : (n : ℝ)⁻¹ * ∑ i ∈ range n, min (Φ fun a => σ (f i a)) (M : ℝ) ≤
      (n : ℝ)⁻¹ * ∑ i ∈ range n, Φ fun a => σ (f i a) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => min_le_left _ _)
      (inv_nonneg.2 n.cast_nonneg)
  linarith

/-- **Strong law along disjoint blocks, mixture form.**  Let `f i : F → J` be injective maps with
pairwise disjoint ranges and let `Ψ a` be integrable against `ν^{⊗F}` for almost every `a ~ μ`.  For
`(a, σ) ~ μ ⊗ ν^{⊗J}` the averages `n⁻¹ ∑_{i<n} Ψ a (σ ∘ f i)` converge almost surely to
`∫ Ψ a d(ν^{⊗F})`. -/
theorem ae_tendsto_mean_prod_infinitePi_blocks [CompleteSpace E] [SecondCountableTopology E]
    {J F : Type*} [Fintype F] (μ : Measure A) (ν : Measure C) [IsProbabilityMeasure ν]
    {f : ℕ → F → J} (hf : ∀ i, Function.Injective (f i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j))) {Ψ : A → (F → C) → E}
    (hΨ : Measurable (Function.uncurry Ψ))
    (hint : ∀ᵐ a ∂μ, Integrable (Ψ a) (Measure.pi fun _ : F => ν)) :
    ∀ᵐ z ∂(μ.prod (Measure.infinitePi fun _ : J => ν)),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, Ψ z.1 (fun k => z.2 (f i k))) atTop
        (𝓝 (∫ y, Ψ z.1 y ∂(Measure.pi fun _ : F => ν))) := by
  refine ae_prod_tendsto_mean_of_ae_ae μ (Measure.infinitePi fun _ : J => ν)
    (Measure.pi fun _ : F => ν) hΨ (e := fun i σ k => σ (f i k))
    (fun i => measurable_pi_iff.2 fun k => measurable_pi_apply (f i k)) ?_
  filter_upwards [hint] with a ha
  exact ae_tendsto_mean_infinitePi_blocks ν hf hdisj (hΨ.comp measurable_prodMk_left) ha

end ProbabilityTheory

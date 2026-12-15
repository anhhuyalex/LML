/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LaplaceTransformENNReal
public import LeanMachineLearning.SpinGlasses.Panchenko.Poisson.PoissonProcessEquivalence

/-!
# The Laplace functional of a Poisson process, and marks of an enumerated process

Let `M` be the counting measure of a Poisson process with intensity `Λ = ∑ₙ rₙ νₙ`, built from
independent blocks. For `x ∈ [0, ∞]` the number `exp(-x)` is `EReal.exp (-(x : EReal))`, and
`exp(-∞) = 0`.

## Main results

* `SpinGlasses.lintegral_exp_neg_lintegral_poissonCountingMeasure`: the Laplace functional
  `E exp(-∑ f(x)) = exp(-∫ (1 - exp(-f)) dΛ)`, for every measurable `f` with values in `[0, ∞]`.
* `SpinGlasses.identDistrib_poissonCountingMeasure_of_counts`: a random measure with independent
  Poisson counts on disjoint sets has the law of the block construction.
* `SpinGlasses.map_tsum_marks_eq_map_lintegral`: if the points `ξ_i`, `i ∈ ℕ`, enumerate a Poisson
  process of intensity `Λ` and `Y_i` are i.i.d. marks of law `τ`, independent of the points, then
  `∑ F(ξ_i, Y_i)` has the law of the sum of `F` over a Poisson process of intensity `Λ ⊗ τ`. The
  enumeration may depend on the points, for example it may be the increasing one.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section A.10.
* [J. F. C. Kingman, *Poisson Processes*, 1993], Sections 3.2 and 5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

universe u

namespace ProbabilityTheory

/-- The generating function of the Poisson law at `b ∈ [0, 1]`:
`∫ b^n dPo(r) = exp(-r (1 - b))`, as a lower Lebesgue integral. -/
theorem lintegral_pow_poissonMeasure_of_le_one (r : ℝ≥0) {b : ℝ≥0∞} (hb : b ≤ 1) :
    ∫⁻ n, b ^ n ∂Po(r) = EReal.exp (-((r * (1 - b) : ℝ≥0∞) : EReal)) := by
  lift b to ℝ≥0 using (hb.trans_lt ENNReal.one_lt_top).ne
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  have h1 : (r : ℝ≥0∞) * (1 - b) = ENNReal.ofReal (r * (1 - b)) := by
    rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_sub _ b.coe_nonneg]
    simp
  have h2 : ∀ n : ℕ, (b : ℝ≥0∞) ^ n = ENNReal.ofReal ((b : ℝ) ^ n) := fun n => by
    rw [ENNReal.ofReal_pow b.coe_nonneg]
    simp
  rw [h1, EReal.exp_neg_coe_ofReal (mul_nonneg r.coe_nonneg (sub_nonneg.2 hb'))]
  simp_rw [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pow_poissonMeasure r _)
    (ae_of_all _ fun n => by positivity), integral_pow_poissonMeasure]
  congr 2
  ring

/-- **Laplace functional of one Poisson block.** If `N ~ Po(r)` is independent of the i.i.d. points
`X_l ~ ν`, then `E exp(-∑_{l < N} f(X_l)) = exp(-∫ (1 - exp(-f)) d(r ν))`. -/
theorem lintegral_exp_neg_sum_poisson_infinitePi {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (r : ℝ≥0) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q : ℕ × (ℕ → S), EReal.exp (-((∑ l ∈ Finset.range q.1, f (q.2 l) : ℝ≥0∞) : EReal))
        ∂(Po(r).prod (Measure.infinitePi fun _ : ℕ => ν)) =
      EReal.exp (-((∫⁻ s, (1 - EReal.exp (-(f s : EReal))) ∂((r : ℝ≥0∞) • ν) : ℝ≥0∞) :
        EReal)) := by
  have hh : Measurable fun s => EReal.exp (-(f s : EReal)) :=
    EReal.measurable_exp_neg_coe_comp hf
  have hle : ∫⁻ s, EReal.exp (-(f s : EReal)) ∂ν ≤ 1 :=
    (lintegral_mono fun s => EReal.exp_neg_coe_le_one _).trans (by simp)
  simp_rw [EReal.exp_neg_coe_sum]
  rw [lintegral_prod _ (measurable_prod_range_block hh).aemeasurable]
  simp_rw [lintegral_prod_infinitePi_const ν _ hh, Finset.card_range]
  rw [lintegral_pow_poissonMeasure_of_le_one r hle, lintegral_smul_measure,
    lintegral_sub hh (hle.trans_lt ENNReal.one_lt_top).ne
      (ae_of_all _ fun s => EReal.exp_neg_coe_le_one _)]
  simp

/-- The expectation of `exp(-∑ X_i)` for the series is the limit for the partial sums. -/
theorem tendsto_lintegral_exp_neg_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, AEMeasurable (X n) P) :
    Tendsto (fun K => ∫⁻ ω, EReal.exp (-((∑ n ∈ Finset.range K, X n ω : ℝ≥0∞) : EReal)) ∂P) atTop
      (𝓝 (∫⁻ ω, EReal.exp (-((∑' n, X n ω : ℝ≥0∞) : EReal)) ∂P)) :=
  tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
    (fun K => EReal.continuous_exp_neg_coe.measurable.comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun n _ => hX n))
    (fun K => ae_of_all _ fun ω => EReal.exp_neg_coe_le_one _) (by simp)
    (ae_of_all _ fun ω =>
      (EReal.continuous_exp_neg_coe.tendsto _).comp (ENNReal.tendsto_nat_tsum _))

end ProbabilityTheory

namespace SpinGlasses

variable {S : Type*} [MeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ν : ℕ → Measure S} [∀ n, IsProbabilityMeasure (ν n)] {r : ℕ → ℝ≥0}
  {B : ℕ → Ω → ℕ × (ℕ → S)}

/-- **Laplace functional of a Poisson process.** Let `M` be the counting measure of a Poisson
process with intensity `Λ = ∑ₙ rₙ νₙ`. For every measurable `f` with values in `[0, ∞]`,
`E exp(-∑ f(x)) = exp(-∫ (1 - exp(-f)) dΛ)`, where the sum `∑ f(x) = ∫ f dM` is over the points of
the process. Both sides may be zero. -/
theorem lintegral_exp_neg_lintegral_poissonCountingMeasure (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, EReal.exp (-((∫⁻ s, f s ∂poissonCountingMeasure (fun n => (B n ω).1)
        (fun n l => (B n ω).2 l) : ℝ≥0∞) : EReal)) ∂P =
      EReal.exp (-((∫⁻ s, (1 - EReal.exp (-(f s : EReal)))
        ∂(Measure.sum fun n => (r n : ℝ≥0∞) • ν n) : ℝ≥0∞) : EReal)) := by
  have := hB.isProbabilityMeasure
  have hT := measurable_sum_range_block hf
  have he := EReal.measurable_exp_neg_coe_comp hT
  have hjoint : HasLaw (fun ω n => B n ω) (Measure.infinitePi fun n =>
      Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P :=
    hB.hasLaw_infinitePi hlaw (aemeasurable_pi_iff.2 fun n => (hlaw n).aemeasurable)
  have hpart : ∀ K : ℕ, ∫⁻ ω, EReal.exp (-((∑ n ∈ Finset.range K,
      ∑ l ∈ Finset.range (B n ω).1, f ((B n ω).2 l) : ℝ≥0∞) : EReal)) ∂P =
      EReal.exp (-((∑ n ∈ Finset.range K, ∫⁻ s, (1 - EReal.exp (-(f s : EReal)))
        ∂((r n : ℝ≥0∞) • ν n) : ℝ≥0∞) : EReal)) := fun K => by
    have h := hjoint.lintegral_comp (f := fun q => ∏ n ∈ Finset.range K,
      EReal.exp (-((∑ l ∈ Finset.range (q n).1, f ((q n).2 l) : ℝ≥0∞) : EReal)))
      (Finset.measurable_prod _ fun n _ => he.comp (measurable_pi_apply n)).aemeasurable
    simp_rw [EReal.exp_neg_coe_sum (Finset.range K)]
    exact (h.trans (lintegral_prod_infinitePi _ _ fun _ => he)).trans 
      (Finset.prod_congr rfl fun n _ => lintegral_exp_neg_sum_poisson_infinitePi (ν n) (r n) hf)
  simp_rw [lintegral_poissonCountingMeasure_eq_tsum_sum _ _ hf, lintegral_sum_measure]
  refine tendsto_nhds_unique (tendsto_lintegral_exp_neg_sum_range fun n =>
    hT.comp_aemeasurable (hlaw n).aemeasurable) ?_
  simp only [hpart]
  exact (EReal.continuous_exp_neg_coe.tendsto _).comp (ENNReal.tendsto_nat_tsum _)

/-- **A random measure with independent Poisson counts is a Poisson process.** If the counts
`M(A)` have the law `Po(Λ(A))` (the point mass at `∞` if `Λ(A) = ∞`), and the counts of finitely
many disjoint sets are independent, then `M` has the law of the counting measure of independent
blocks with intensity `Λ = ∑ₙ rₙ νₙ`. -/
theorem identDistrib_poissonCountingMeasure_of_counts {S : Type u} [MeasurableSpace S]
    {ν : ℕ → Measure S} [∀ n, IsProbabilityMeasure (ν n)] {B : ℕ → Ω → ℕ × (ℕ → S)}
    (hBm : ∀ n, Measurable (B n)) (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {Λ : Measure S} (hΛ : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) = Λ)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {M : Ω' → Measure S} (hM : Measurable M)
    (hcount : ∀ A, MeasurableSet A → HasLaw (fun ω => M ω A) (if Λ A = ∞ then Measure.dirac ∞ else
      Po((Λ A).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) Q)
    (hind : ∀ (κ : Type u) [Fintype κ] (A : κ → Set S), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) → iIndepFun (fun i ω => M ω (A i)) Q) :
    IdentDistrib M (fun ω => poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l))
      Q P := by
  have := hB.isProbabilityMeasure
  have : IsProbabilityMeasure Q := (hind PEmpty (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim)).isProbabilityMeasure
  have hMB := measurable_poissonCountingMeasure_comp hBm
  refine ⟨hM.aemeasurable, hMB.aemeasurable, ?_⟩
  refine Measure.map_eq_of_disjoint_eval_eq hM hMB fun κ _ A hA hdisj => ?_
  rw [(hasLaw_poissonCountingMeasure_disjoint ν r hBm hB hlaw hΛ.symm hA hdisj).map_eq]
  exact ((iIndepFun_iff_hasLaw_pi_pi fun i => hcount (A i) (hA i)).1 (hind κ A hA hdisj)).map_eq

/-! ### Independent marks of an enumerated process -/

/-- The value `g ∈ [0, ∞]` with `exp(-g) = E exp(-F(Y))`, for a function `F` of a mark `Y`. -/
private lemma exists_exp_neg_eq_lintegral {T : Type*} [MeasurableSpace T] (τ : Measure T)
    [IsProbabilityMeasure τ] {F : S × T → ℝ≥0∞} (hF : Measurable F) :
    ∃ G : S → ℝ≥0∞, Measurable G ∧
      ∀ x, EReal.exp (-(G x : EReal)) = ∫⁻ y, EReal.exp (-(F (x, y) : EReal)) ∂τ := by
  have hh : Measurable fun x => ∫⁻ y, EReal.exp (-(F (x, y) : EReal)) ∂τ :=
    (EReal.measurable_exp_neg_coe_comp hF).lintegral_prod_right'
  refine ⟨fun x => (-ENNReal.log (∫⁻ y, EReal.exp (-(F (x, y) : EReal)) ∂τ)).toENNReal,
    hh.ennreal_log.neg.ereal_toENNReal, fun x => ?_⟩
  have hle : ∫⁻ y, EReal.exp (-(F (x, y) : EReal)) ∂τ ≤ 1 :=
    (lintegral_mono fun y => EReal.exp_neg_coe_le_one _).trans (by simp)
  rw [EReal.coe_toENNReal (EReal.neg_nonneg.2 (ENNReal.log_le_zero_iff.2 hle)), neg_neg,
    ENNReal.exp_log]

/-- Averaging over the marks first: if `exp(-G(x)) = E exp(-F(x, Y))`, then for i.i.d. marks and
fixed points `x_i`, `E exp(-∑ F(x_i, Y_i)) = exp(-∑ G(x_i))`. -/
private lemma lintegral_exp_neg_tsum_infinitePi {T : Type*} [MeasurableSpace T] (τ : Measure T)
    [IsProbabilityMeasure τ] {F : S × T → ℝ≥0∞} (hF : Measurable F) {G : S → ℝ≥0∞}
    (hG : ∀ x, EReal.exp (-(G x : EReal)) = ∫⁻ y, EReal.exp (-(F (x, y) : EReal)) ∂τ) (x : ℕ → S) :
    ∫⁻ y, EReal.exp (-((∑' i, F (x i, y i) : ℝ≥0∞) : EReal)) ∂Measure.infinitePi (fun _ : ℕ => τ) =
      EReal.exp (-((∑' i, G (x i) : ℝ≥0∞) : EReal)) := by
  have hFi : ∀ i, Measurable fun y => F (x i, y) := fun i => hF.comp measurable_prodMk_left
  refine tendsto_nhds_unique (tendsto_lintegral_exp_neg_sum_range fun i =>
    ((hFi i).comp (measurable_pi_apply i)).aemeasurable) ?_
  have hpart : ∀ K : ℕ, ∫⁻ y, EReal.exp (-((∑ i ∈ Finset.range K, F (x i, y i) : ℝ≥0∞) : EReal))
      ∂Measure.infinitePi (fun _ : ℕ => τ) =
      EReal.exp (-((∑ i ∈ Finset.range K, G (x i) : ℝ≥0∞) : EReal)) := fun K => by
    simp_rw [EReal.exp_neg_coe_sum, hG]
    exact lintegral_prod_infinitePi (fun _ : ℕ => τ) _ fun i =>
      EReal.measurable_exp_neg_coe_comp (hFi i)
  simp only [hpart]
  exact (EReal.continuous_exp_neg_coe.tendsto _).comp (ENNReal.tendsto_nat_tsum _)

/-- Integrating over the marks: `∫ (1 - exp(-F)) d(Λ ⊗ τ) = ∫ (1 - exp(-G)) dΛ` if
`exp(-G(x)) = E exp(-F(x, Y))`. -/
private lemma lintegral_one_sub_exp_neg_prod {T : Type*} [MeasurableSpace T] (Λ : Measure S)
    (τ : Measure T) [IsProbabilityMeasure τ] {F : S × T → ℝ≥0∞} (hF : Measurable F)
    {G : S → ℝ≥0∞}
    (hG : ∀ x, EReal.exp (-(G x : EReal)) = ∫⁻ y, EReal.exp (-(F (x, y) : EReal)) ∂τ) :
    ∫⁻ p, (1 - EReal.exp (-(F p : EReal))) ∂(Λ.prod τ) =
      ∫⁻ x, (1 - EReal.exp (-(G x : EReal))) ∂Λ := by
  have hm : Measurable fun p => 1 - EReal.exp (-(F p : EReal)) :=
    measurable_const.sub (EReal.measurable_exp_neg_coe_comp hF)
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hle : ∫⁻ y, EReal.exp (-(F (x, y) : EReal)) ∂τ ≤ 1 :=
    (lintegral_mono fun y => EReal.exp_neg_coe_le_one _).trans (by simp)
  have hFx : Measurable fun y => F (x, y) := hF.comp measurable_prodMk_left
  rw [hG, lintegral_sub (EReal.measurable_exp_neg_coe_comp hFx)
    (hle.trans_lt ENNReal.one_lt_top).ne (ae_of_all _ fun y => EReal.exp_neg_coe_le_one _)]
  simp

/-- The Laplace transform of `∑ F(ξ_i, Y_i)` for an enumerated Poisson process `(ξ_i)` of intensity
`Λ` with i.i.d. marks `Y_i` of law `τ`: it is `exp(-∫ (1 - exp(-F)) d(Λ ⊗ τ))`. -/
theorem lintegral_exp_neg_tsum_marks {T : Type*} [MeasurableSpace T] {τ : Measure T}
    [IsProbabilityMeasure τ] (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {ξ : ℕ → Ω' → S} {Y : ℕ → Ω' → T} (hξ : ∀ i, Measurable (ξ i))
    (hM : IdentDistrib (fun ω => Measure.sum fun i => Measure.dirac (ξ i ω))
      (fun ω => poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)) Q P)
    (hY : HasLaw (fun ω i => Y i ω) (Measure.infinitePi fun _ : ℕ => τ) Q)
    (hξY : IndepFun (fun ω i => ξ i ω) (fun ω i => Y i ω) Q)
    {F : S × T → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, EReal.exp (-((∑' i, F (ξ i ω, Y i ω) : ℝ≥0∞) : EReal)) ∂Q =
      EReal.exp (-((∫⁻ p, (1 - EReal.exp (-(F p : EReal)))
        ∂((Measure.sum fun n => (r n : ℝ≥0∞) • ν n).prod τ) : ℝ≥0∞) : EReal)) := by
  obtain ⟨G, hGm, hG⟩ := exists_exp_neg_eq_lintegral τ hF
  have hξm : Measurable fun ω i => ξ i ω := measurable_pi_iff.2 hξ
  have hH : Measurable fun z : (ℕ → S) × (ℕ → T) =>
      EReal.exp (-((∑' i, F (z.1 i, z.2 i) : ℝ≥0∞) : EReal)) :=
    EReal.measurable_exp_neg_coe_comp (Measurable.tsum fun i => hF.comp (by fun_prop))
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map hξm.aemeasurable hY.aemeasurable).1 hξY
  calc ∫⁻ ω, EReal.exp (-((∑' i, F (ξ i ω, Y i ω) : ℝ≥0∞) : EReal)) ∂Q
      = ∫⁻ ω, EReal.exp (-((∑' i, G (ξ i ω) : ℝ≥0∞) : EReal)) ∂Q := by
        rw [← lintegral_map' hH.aemeasurable (hξm.aemeasurable.prodMk hY.aemeasurable), hpair,
          hY.map_eq, lintegral_prod _ hH.aemeasurable, lintegral_map hH.lintegral_prod_right' hξm]
        exact lintegral_congr fun ω => lintegral_exp_neg_tsum_infinitePi τ hF hG _
    _ = ∫⁻ ω, EReal.exp (-((∫⁻ s, G s ∂(Measure.sum fun i => Measure.dirac (ξ i ω)) : ℝ≥0∞) :
          EReal)) ∂Q := by
        simp_rw [lintegral_sum_measure, lintegral_dirac' _ hGm]
    _ = ∫⁻ ω, EReal.exp (-((∫⁻ s, G s ∂poissonCountingMeasure (fun n => (B n ω).1)
          (fun n l => (B n ω).2 l) : ℝ≥0∞) : EReal)) ∂P :=
        (hM.comp (EReal.measurable_exp_neg_coe_comp
          (Measure.measurable_lintegral hGm))).lintegral_eq
    _ = _ := by
        rw [lintegral_exp_neg_lintegral_poissonCountingMeasure hB hlaw hGm,
          lintegral_one_sub_exp_neg_prod _ τ hF hG]

/-- **Marking an enumerated Poisson process.** Let `ξ_i`, `i ∈ ℕ`, be random points whose counting
measure `∑ δ_{ξ_i}` is a Poisson process of intensity `Λ = ∑ₙ rₙ νₙ`, and let `Y_i` be i.i.d. marks
of law `τ`, independent of the sequence `(ξ_i)`. Then for every measurable `F` with values in
`[0, ∞]` the sum `∑ F(ξ_i, Y_i)` has the law of the sum of `F` over the points of a Poisson process
of intensity `Λ ⊗ τ`. The order of the points is arbitrary; it may depend on the process. -/
theorem map_tsum_marks_eq_map_lintegral {T : Type*} [MeasurableSpace T] {τ : Measure T}
    [IsProbabilityMeasure τ] (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {ξ : ℕ → Ω' → S} {Y : ℕ → Ω' → T} (hξ : ∀ i, Measurable (ξ i))
    (hM : IdentDistrib (fun ω => Measure.sum fun i => Measure.dirac (ξ i ω))
      (fun ω => poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)) Q P)
    (hY : HasLaw (fun ω i => Y i ω) (Measure.infinitePi fun _ : ℕ => τ) Q)
    (hξY : IndepFun (fun ω i => ξ i ω) (fun ω i => Y i ω) Q)
    {Ω'' : Type*} [MeasurableSpace Ω''] {R : Measure Ω''} {ν' : ℕ → Measure (S × T)}
    [∀ n, IsProbabilityMeasure (ν' n)] {r' : ℕ → ℝ≥0} {C : ℕ → Ω'' → ℕ × (ℕ → S × T)}
    (hC : iIndepFun C R)
    (hClaw : ∀ n, HasLaw (C n) (Po(r' n).prod (Measure.infinitePi fun _ : ℕ => ν' n)) R)
    (hν' : (Measure.sum fun n => (r' n : ℝ≥0∞) • ν' n) =
      (Measure.sum fun n => (r n : ℝ≥0∞) • ν n).prod τ)
    {F : S × T → ℝ≥0∞} (hF : Measurable F) :
    Q.map (fun ω => ∑' i, F (ξ i ω, Y i ω)) =
      R.map fun ω => ∫⁻ p, F p ∂poissonCountingMeasure (fun n => (C n ω).1)
        (fun n l => (C n ω).2 l) := by
  have := hC.isProbabilityMeasure
  have hYi : ∀ i, AEMeasurable (Y i) Q := aemeasurable_pi_iff.1 hY.aemeasurable
  have hSm : AEMeasurable (fun ω => ∑' i, F (ξ i ω, Y i ω)) Q :=
    AEMeasurable.tsum fun i => hF.comp_aemeasurable ((hξ i).aemeasurable.prodMk (hYi i))
  have hCm : AEMeasurable (fun ω => ∫⁻ p, F p ∂poissonCountingMeasure (fun n => (C n ω).1)
      (fun n l => (C n ω).2 l)) R :=
    ((Measure.measurable_lintegral hF).comp measurable_poissonCountingMeasure).comp_aemeasurable
      (f := fun ω n => C n ω) (aemeasurable_pi_iff.2 fun n => (hClaw n).aemeasurable)
  have := (Measure.isProbabilityMeasure_map_iff hSm).2 ‹_›
  have := (Measure.isProbabilityMeasure_map_iff hCm).2 ‹_›
  refine Measure.ext_of_lintegral_exp_neg_nat_mul fun n => ?_
  have hn : Measurable fun x : ℝ≥0∞ => EReal.exp (-((n * x : ℝ≥0∞) : EReal)) :=
    EReal.measurable_exp_neg_coe_comp (measurable_const_mul _)
  have hnF : Measurable fun p => (n : ℝ≥0∞) * F p := hF.const_mul _
  rw [lintegral_map' hn.aemeasurable hSm, lintegral_map' hn.aemeasurable hCm]
  simp_rw [← ENNReal.tsum_mul_left, ← lintegral_const_mul _ hF]
  rw [lintegral_exp_neg_tsum_marks hB hlaw hξ hM hY hξY hnF,
    lintegral_exp_neg_lintegral_poissonCountingMeasure hC hClaw hnF, hν']

end SpinGlasses

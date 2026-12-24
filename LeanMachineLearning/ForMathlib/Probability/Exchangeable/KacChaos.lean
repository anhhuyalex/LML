/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.TendstoInDistributionConst
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IteratedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.ProductOfAverages
public import TauCeti.Analysis.Normed.Ring.ProdSubProd
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.ConvergenceInMeasure
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import TauCeti.Probability.Exchangeability.Family
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Kac's chaos and the Sznitman–Tanaka theorem

A system of `N` particles is a random vector `(Y k)` indexed by a finite type `κ`, with values in
a space `X`. A family of systems whose sizes tend to infinity is *chaotic* with limit law `ν` when,
for every fixed `m`, the joint law of `m` distinct particles converges weakly to the product
`ν^{⊗ m}`. For exchangeable particles this is equivalent to the convergence of the joint law of
two particles, and to the convergence of the empirical measure `N⁻¹ ∑ k, δ_{Y k}` to the constant
`ν`, in probability or in law (Sznitman, Tanaka).

The systems are indexed by an arbitrary type with an arbitrary filter, each system lives on its own
probability space, and the particles are indexed by arbitrary finite types. The space `X` is
second-countable and pseudometrizable.

The implication "empirical measures ⟹ marginals" is a special case of a statement about random
limits: if the empirical measures of exchangeable systems converge in law to a *random* probability
measure `η`, then the joint law of `m` particles converges to the mixture `E η^{⊗ m}`. Chaos is the
case of a deterministic limit. In a spin glass the exchangeable objects are the replicas and the
limit is random.

## Main definitions

* `ProbabilityTheory.IsKacChaotic`: the joint laws of `m` distinct particles converge to `ν^{⊗ m}`.

## Main results

* `ProbabilityTheory.tendsto_integral_marginal_of_tendstoInDistribution_empiricalMeasure`: random
  limits of empirical measures give mixtures of product measures.
* `ProbabilityTheory.tendsto_measure_empiricalMeasure_notMem_nhds_of_pair`: convergence of the pair
  marginals gives convergence of the empirical measures. No exchangeability is needed.
* `ProbabilityTheory.isKacChaotic_tfae`: the Sznitman–Tanaka theorem.
* `ProbabilityTheory.abs_integral_prod_sub_prod_integral_le`: a quantitative form for products of
  bounded test functions.

## References

* M. Kac, *Foundations of kinetic theory* (1956).
* L.-P. Chaintron and A. Diez, *Propagation of chaos: a review of models, methods and applications.
  I*, arXiv:2203.00446, Definition 3.18 and Lemmas 3.11, 3.14, 3.19.
* A.-S. Sznitman, *Topics in propagation of chaos*, Lecture Notes in Math. 1464 (1991),
  Chapter I, Definition 2.1, Proposition 2.2 and Remark 2.3.
-/

@[expose] public section

open MeasureTheory Filter TauCeti.Probability TopologicalSpace
open scoped Topology BoundedContinuousFunction ENNReal NNReal

namespace ProbabilityTheory

section FiniteSystem

variable {Ω κ X : Type*} [MeasurableSpace Ω] [Fintype κ] [MeasurableSpace X] {P : Measure Ω}

omit [Fintype κ] in
/-- A finite family of random variables is exchangeable if its joint law is invariant under
permutations of the index set. -/
theorem exchangeableFamily_of_forall_perm [Finite κ] {Y : κ → Ω → X}
    (hY : ∀ k, AEMeasurable (Y k) P)
    (h : ∀ π : Equiv.Perm κ, P.map (fun ω k => Y (π k) ω) = P.map fun ω k => Y k ω) :
    ExchangeableFamily P Y := by
  refine .intro fun m a b ha hb => ?_
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  have hr : Measurable fun (x : κ → X) j => x (a j) := by fun_prop
  have h1 := congrArg (Measure.map fun (x : κ → X) j => x (a j)) (h π)
  rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable (by fun_prop),
    AEMeasurable.map_map_of_aemeasurable hr.aemeasurable (by fun_prop)] at h1
  simpa only [blockLaw_def, Function.comp_def, hπ] using h1.symm

omit [Fintype κ] in
/-- A map which commutes with the permutations of the particles preserves exchangeability. -/
theorem _root_.TauCeti.Probability.ExchangeableFamily.comp_equivariant [Finite κ]
    [IsFiniteMeasure P] {X' : Type*}
    [MeasurableSpace X'] {Y : κ → Ω → X} (hexch : ExchangeableFamily P Y)
    (hY : ∀ k, AEMeasurable (Y k) P) {Φ : (κ → X) → κ → X'} (hΦ : Measurable Φ)
    (hσ : ∀ (σ : Equiv.Perm κ) (x : κ → X), Φ (x ∘ σ) = Φ x ∘ σ) :
    ExchangeableFamily P fun k ω => Φ (fun j => Y j ω) k := by
  refine exchangeableFamily_of_forall_perm
    (fun k => ((measurable_pi_apply k).comp hΦ).comp_aemeasurable (by fun_prop)) fun σ => ?_
  have h1 := congrArg (Measure.map Φ)
    (hexch.map_eq_of_injective hY σ.injective Function.injective_id)
  rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (by fun_prop),
    AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (by fun_prop)] at h1
  refine Eq.trans (congrArg (fun f => P.map f) (funext fun ω => ?_)) h1
  exact (hσ σ fun j => Y j ω).symm

omit [Fintype κ] in
/-- In an exchangeable system the mean of a function of `m` distinct particles does not depend on
the choice of the particles. -/
theorem _root_.TauCeti.Probability.ExchangeableFamily.integral_comp_eq {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : κ → Ω → X} (hexch : ExchangeableFamily P Y)
    (hY : ∀ k, AEMeasurable (Y k) P) {e e' : Fin m → κ} (he : e.Injective) (he' : e'.Injective)
    {F : (Fin m → X) → E} (hF : AEStronglyMeasurable F (blockLaw P Y e)) :
    ∫ ω, F (fun j => Y (e j) ω) ∂P = ∫ ω, F (fun j => Y (e' j) ω) ∂P := by
  have hlaw := hexch.blockLaw_eq e e' he he'
  rw [blockLaw_def] at hF hlaw
  rw [blockLaw_def] at hlaw
  rw [← integral_map (φ := fun ω j => Y (e j) ω) (by fun_prop) hF]
  rw [hlaw] at hF
  rw [← integral_map (φ := fun ω j => Y (e' j) ω) (by fun_prop) hF]
  exact congrArg (fun μ => ∫ y, F y ∂μ) hlaw

/-- **The integral of a function of `m` points against the `m`-th power of an empirical measure** is
the average of the function over all `m`-tuples of atoms. -/
theorem integral_pi_empiricalMeasureOfFintype {J E : Type*} [Fintype J] [DecidableEq J] [Nonempty κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : κ → X) {F : (J → X) → E}
    (hF : StronglyMeasurable F) :
    ∫ y, F y ∂(Measure.pi fun _ : J => (empiricalMeasureOfFintype x : Measure X)) =
      ((Fintype.card κ : ℝ)⁻¹ ^ Fintype.card J) • ∑ u : J → κ, F fun j => x (u j) := by
  let : MeasurableSpace κ := ⊤
  have h : Measure.pi (fun _ : J => (empiricalMeasureOfFintype x : Measure X)) =
      (empiricalMeasureOfFintype fun (u : J → κ) j => x (u j) : Measure (J → X)) := by
    simp_rw [empiricalMeasureOfFintype_eq_map_uniformOn]
    rw [← Measure.pi_map_pi fun _ : J => (measurable_of_countable x).aemeasurable,
      ← uniformOn_pi (f := fun _ : J => (Set.univ : Set κ)), Set.pi_univ]
  rw [h, integral_empiricalMeasureOfFintype hF]
  simp

/-- **Second moment of an average.** If the squares of the variables have means at most `B` and the
products of two different variables have means at most `δ`, then the square of the average of `N`
variables has mean at most `B / N + δ`. -/
theorem integral_sq_average_le {Z : κ → Ω → ℝ} {B δ : ℝ}
    (hi : ∀ k l, Integrable (fun ω => Z k ω * Z l ω) P) (hB : ∀ k, ∫ ω, Z k ω ^ 2 ∂P ≤ B)
    (hδ0 : 0 ≤ δ) (hδ : ∀ k l, k ≠ l → ∫ ω, Z k ω * Z l ω ∂P ≤ δ) :
    ∫ ω, ((Fintype.card κ : ℝ)⁻¹ * ∑ k, Z k ω) ^ 2 ∂P ≤ B / Fintype.card κ + δ := by
  classical
  have hterm (k l : κ) : ∫ ω, Z k ω * Z l ω ∂P ≤ (if k = l then B else 0) + δ := by
    split_ifs with h
    · subst h; simpa only [← sq] using (hB k).trans (by linarith)
    · simpa using hδ k l h
  have hsq (ω : Ω) : ((Fintype.card κ : ℝ)⁻¹ * ∑ k, Z k ω) ^ 2 =
      ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ k, ∑ l, Z k ω * Z l ω := by
    rw [mul_pow, sq (∑ k, Z k ω), Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
  simp_rw [integral_finsetSum _ fun l _ => hi _ l]
  calc ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ k, ∑ l, ∫ ω, Z k ω * Z l ω ∂P
      ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ k : κ, ∑ l : κ, ((if k = l then B else 0) + δ) := by
        gcongr with k _ l _; exact hterm k l
    _ = B / Fintype.card κ * ((Fintype.card κ : ℝ) / Fintype.card κ) +
        δ * ((Fintype.card κ : ℝ) / Fintype.card κ) ^ 2 := by
        simp [Finset.sum_add_distrib]; ring
    _ ≤ B / Fintype.card κ + δ := by
        rcases isEmpty_or_nonempty κ with h | h
        · simpa using hδ0
        · simp

/-- **Marginals of an exchangeable system and its empirical measure.** Let `F` be a function of `m`
points, bounded by `C`. For an exchangeable system of `N` particles, the mean of `F` at `m` distinct
particles agrees, up to `2 C m (m - 1) / N`, with the mean of the integral of `F` against the `m`-th
power of the empirical measure. -/
theorem abs_integral_marginal_sub_integral_pi_empiricalMeasure_le {m : ℕ} [Nonempty κ]
    [IsProbabilityMeasure P] {Y : κ → Ω → X} (hY : ∀ k, AEMeasurable (Y k) P)
    (hexch : ExchangeableFamily P Y) {F : (Fin m → X) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ y, |F y| ≤ C) (e : Fin m ↪ κ) :
    |∫ ω, F (fun j => Y (e j) ω) ∂P -
        ∫ ω, ∫ y, F y ∂(Measure.pi fun _ : Fin m =>
          (empiricalMeasureOfFintype fun k => Y k ω : Measure X)) ∂P| ≤
      2 * C * (m * (m - 1) / Fintype.card κ) := by
  have h := norm_integral_average_tuples_sub_le (J := Fin m) (X := fun ω k => Y k ω)
    (by fun_prop) (fun π => hexch.map_eq_of_injective hY π.injective Function.injective_id)
    hF.stronglyMeasurable hC e
  simp_rw [integral_pi_empiricalMeasureOfFintype _ hF.stronglyMeasurable]
  rw [abs_sub_comm]
  simpa using h

/-- **The empirical mean of a bounded function.** If `h` is bounded by `C`, `|c| ≤ C`, and the
correlations of `h - c` at two distinct particles are at most `δ`, then the mean square distance
between `c` and the empirical mean of `h` is at most `4 C² / N + δ`. -/
theorem integral_sq_integral_empiricalMeasure_sub_le [Nonempty κ] [IsProbabilityMeasure P]
    {Y : κ → Ω → X} (hY : ∀ k, AEMeasurable (Y k) P) {h : X → ℝ} (hh : Measurable h) {C c δ : ℝ}
    (hC : ∀ x, |h x| ≤ C) (hc : |c| ≤ C) (hδ0 : 0 ≤ δ)
    (hδ : ∀ k l, k ≠ l → ∫ ω, (h (Y k ω) - c) * (h (Y l ω) - c) ∂P ≤ δ) :
    ∫ ω, (∫ x, h x ∂(empiricalMeasureOfFintype fun k => Y k ω : Measure X) - c) ^ 2 ∂P ≤
      (2 * C) ^ 2 / Fintype.card κ + δ := by
  have hb (x : X) : |h x - c| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hC x])
  have hm (k : κ) : AEMeasurable (fun ω => h (Y k ω) - c) P :=
    (hh.comp_aemeasurable (hY k)).sub_const c
  have hC0 : 0 ≤ 2 * C := by linarith [abs_nonneg c]
  have key := integral_sq_average_le (P := P) (Z := fun k ω => h (Y k ω) - c) (B := (2 * C) ^ 2)
    (fun k l => .of_bound ((hm k).mul (hm l)).aestronglyMeasurable (2 * C * (2 * C))
      (ae_of_all _ fun ω => by
        rw [norm_mul]; exact mul_le_mul (hb _) (hb _) (norm_nonneg _) hC0))
    (fun k => (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_const _)
      (ae_of_all _ fun ω => sq_le_sq' (abs_le.1 (hb _)).1 (abs_le.1 (hb _)).2)).trans_eq
        (by simp)) hδ0 hδ
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω => ?_)) key
  dsimp only
  rw [integral_empiricalMeasureOfFintype hh.stronglyMeasurable, smul_eq_mul]
  simp [Finset.sum_sub_distrib, mul_sub]

/-- The mean of a product of random variables bounded by `C` is close to the product of constants
bounded by `C`, if every factor is close to its constant in mean. -/
theorem abs_integral_prod_sub_prod_le [IsFiniteMeasure P] {J : Type*} [Fintype J]
    {a : J → Ω → ℝ} {b : J → ℝ} {C r : ℝ} (ha : ∀ j, AEStronglyMeasurable (a j) P)
    (haC : ∀ j ω, |a j ω| ≤ C) (hbC : ∀ j, |b j| ≤ C) (hr : ∀ j, ∫ ω, |a j ω - b j| ∂P ≤ r) :
    |∫ ω, (∏ j, a j ω - ∏ j, b j) ∂P| ≤ Fintype.card J * (C ^ (Fintype.card J - 1) * r) := by
  have hdiff (j : J) : Integrable (fun ω => |a j ω - b j|) P :=
    (Integrable.of_bound ((ha j).sub aestronglyMeasurable_const) (C + C)
      (ae_of_all _ fun ω => (norm_sub_le _ _).trans (add_le_add (haC j ω) (hbC j)))).abs
  calc |∫ ω, (∏ j, a j ω - ∏ j, b j) ∂P|
    _ ≤ ∫ ω, C ^ (Fintype.card J - 1) * ∑ j, |a j ω - b j| ∂P :=
      norm_integral_le_of_norm_le (f := fun ω => ∏ j, a j ω - ∏ j, b j)
        (g := fun ω => C ^ (Fintype.card J - 1) * ∑ j, |a j ω - b j|)
        ((integrable_finsetSum _ fun j _ => hdiff j).const_mul _)
        (ae_of_all _ fun ω => by
          simpa using TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub Finset.univ
            (a := fun j => a j ω) (b := b) (fun j _ => haC j ω) (fun j _ => hbC j))
    _ = ∑ j, C ^ (Fintype.card J - 1) * ∫ ω, |a j ω - b j| ∂P := by
      rw [integral_const_mul, integral_finsetSum _ fun j _ => hdiff j, Finset.mul_sum]
    _ ≤ ∑ _j : J, C ^ (Fintype.card J - 1) * r := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hr j) (pow_nonneg ((abs_nonneg _).trans (hbC j)) _)
    _ = _ := by simp

/-- **Quantitative Sznitman–Tanaka theorem.** Let `(Y k)` be an exchangeable system of `N`
particles, `h j` measurable functions bounded by `C`, for `j < m`, and `ν` a probability measure.
Suppose that the centred functions `h j - ∫ h j dν` have correlation at most `δ` at two distinct
particles. Then the mean of `∏ j, h j` at `m` distinct particles is `∏ j, ∫ h j dν` up to
`2 C ^ m m (m - 1) / N + m C ^ (m - 1) √(4 C² / N + δ)`. -/
theorem abs_integral_prod_sub_prod_integral_le {m : ℕ} [Nonempty κ] [IsProbabilityMeasure P]
    {Y : κ → Ω → X} (hY : ∀ k, AEMeasurable (Y k) P) (hexch : ExchangeableFamily P Y)
    (ν : Measure X) [IsProbabilityMeasure ν] {h : Fin m → X → ℝ} (hh : ∀ j, Measurable (h j))
    {C δ : ℝ} (hC : ∀ j x, |h j x| ≤ C) (hδ0 : 0 ≤ δ)
    (hδ : ∀ j k l, k ≠ l →
      ∫ ω, (h j (Y k ω) - ∫ x, h j x ∂ν) * (h j (Y l ω) - ∫ x, h j x ∂ν) ∂P ≤ δ)
    (e : Fin m ↪ κ) :
    |∫ ω, ∏ j, h j (Y (e j) ω) ∂P - ∏ j, ∫ x, h j x ∂ν| ≤
      2 * C ^ m * (m * (m - 1) / Fintype.card κ) +
        m * (C ^ (m - 1) * √((2 * C) ^ 2 / Fintype.card κ + δ)) := by
  have hc (j : Fin m) : |∫ x, h j x ∂ν| ≤ C := abs_integral_le_of_forall_abs_le _ (hC j)
  have hF : Measurable fun y : Fin m → X => ∏ j, h j (y j) :=
    Finset.measurable_prod _ fun j _ => (hh j).comp (measurable_pi_apply j)
  have h1 := abs_integral_marginal_sub_integral_pi_empiricalMeasure_le hY hexch hF (C := C ^ m)
    (fun y => by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hC j _).trans_eq
        (by simp)) e
  simp_rw [integral_fintype_prod_eq_prod] at h1
  let a (j : Fin m) (ω : Ω) : ℝ :=
    ∫ x, h j x ∂(empiricalMeasureOfFintype fun k => Y k ω : Measure X)
  have ha (j : Fin m) : AEStronglyMeasurable (a j) P := by
    have hk (k : κ) : AEMeasurable (fun ω => h j (Y k ω)) P := (hh j).comp_aemeasurable (hY k)
    have : AEMeasurable (fun ω => ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ k, h j (Y k ω)) P := by
      fun_prop
    simpa only [a, integral_empiricalMeasureOfFintype (hh j).stronglyMeasurable]
      using this.aestronglyMeasurable
  have haC (j : Fin m) (ω : Ω) : |a j ω| ≤ C := abs_integral_le_of_forall_abs_le _ (hC j)
  have hroot (j : Fin m) : ∫ ω, |a j ω - ∫ x, h j x ∂ν| ∂P ≤
      √((2 * C) ^ 2 / Fintype.card κ + δ) :=
    Real.le_sqrt_of_sq_le ((sq_integral_abs_le_integral_sq (.of_bound
      (((ha j).sub aestronglyMeasurable_const).pow 2) ((C + C) ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (haC j ω) (hc j))) 2))).trans
      (integral_sq_integral_empiricalMeasure_sub_le hY (hh j) (hC j) (hc j) hδ0 (hδ j)))
  have h2 := abs_integral_prod_sub_prod_le ha haC hc hroot
  rw [integral_sub (.of_bound (Finset.aestronglyMeasurable_fun_prod _ fun j _ => ha j) (C ^ m)
    (ae_of_all _ fun ω => by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => haC j ω).trans_eq
        (by simp))) (integrable_const _), integral_const, probReal_univ, one_smul,
    Fintype.card_fin] at h2
  linarith [abs_sub_le (∫ ω, ∏ j, h j (Y (e j) ω) ∂P) (∫ ω, ∏ j, a j ω ∂P)
    (∏ j, ∫ x, h j x ∂ν)]

end FiniteSystem

section Limit

variable {ι X : Type*} {κ : ι → Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι}
  [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  {Y : ∀ i, κ i → Ω i → X} {ν : ProbabilityMeasure X}

/-- **Kac's chaos.** The systems of particles `(Y i k)`, for `k : κ i`, are chaotic along the filter
`l` with limit law `ν` if for every `m` the joint law of `m` distinct particles converges weakly to
the product `ν^{⊗ m}`, uniformly in the choice of the particles. The pairs of an index `i` and an
injection of `Fin m` into `κ i` carry the filter induced by `l`, so a system with less than `m`
particles imposes no condition for this `m`. -/
def IsKacChaotic [OpensMeasurableSpace X] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (Y : ∀ i, κ i → Ω i → X) (l : Filter ι) (ν : ProbabilityMeasure X) : Prop :=
  ∀ m : ℕ, TendstoInDistribution (fun (p : Σ i, Fin m ↪ κ i) ω j => Y p.1 (p.2 j) ω)
    (l.comap Sigma.fst) id (fun p => P p.1) (Measure.pi fun _ : Fin m => (ν : Measure X))

theorem isKacChaotic_def [OpensMeasurableSpace X] :
    IsKacChaotic P Y l ν ↔
      ∀ m : ℕ, TendstoInDistribution (fun (p : Σ i, Fin m ↪ κ i) ω j => Y p.1 (p.2 j) ω)
        (l.comap Sigma.fst) id (fun p => P p.1) (Measure.pi fun _ : Fin m => (ν : Measure X)) :=
  Iff.rfl

/-- Along a family of systems which are chaotic with limit law `ν`, the joint law of any `m`
distinct particles, chosen in each system, converges to `ν^{⊗ m}`. -/
theorem IsKacChaotic.tendstoInDistribution [OpensMeasurableSpace X] (h : IsKacChaotic P Y l ν)
    {m : ℕ} (e : ∀ i, Fin m ↪ κ i) :
    TendstoInDistribution (fun i ω j => Y i (e i j) ω) l id P
      (Measure.pi fun _ : Fin m => (ν : Measure X)) :=
  (h m).comp_tendsto (f := fun i => ⟨i, e i⟩) (tendsto_comap_iff.2 (by exact tendsto_id))

/-- Chaos in terms of the means of bounded continuous functions. -/
theorem isKacChaotic_iff_tendsto_integral [OpensMeasurableSpace X]
    (hY : ∀ i k, AEMeasurable (Y i k) (P i)) :
    IsKacChaotic P Y l ν ↔ ∀ (m : ℕ) (F : (Fin m → X) →ᵇ ℝ),
      Tendsto (fun p : Σ i, Fin m ↪ κ i => ∫ ω, F (fun j => Y p.1 (p.2 j) ω) ∂P p.1)
        (l.comap Sigma.fst) (𝓝 (∫ y, F y ∂(Measure.pi fun _ : Fin m => (ν : Measure X)))) :=
  forall_congr' fun _ => tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun p => by fun_prop) aemeasurable_id

/-- **Chaos passes to continuous images.** If the systems `(Y i k)` are chaotic with limit law `ν`,
then the systems `(f (Y i k))` are chaotic with limit law the image of `ν` under `f`. -/
theorem IsKacChaotic.continuous_comp [OpensMeasurableSpace X] {X' : Type*} [TopologicalSpace X']
    [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X'] {f : X → X'}
    (h : IsKacChaotic P Y l ν) (hf : Continuous f) :
    IsKacChaotic P (fun i k ω => f (Y i k ω)) l (ν.map f) := fun m =>
  have hF : Continuous fun (y : Fin m → X) j => f (y j) := by fun_prop
  ((h m).continuous_comp hF).congr_map
    (fun p => hF.measurable.comp_aemeasurable ((h m).forall_aemeasurable p)) aemeasurable_id
    (.of_forall fun _ => rfl) <| by
      simp [Measure.pi_map_pi fun _ => hf.measurable.aemeasurable]

/-- **Chaos from one choice of particles.** For exchangeable systems it is enough to know the limit
of the joint law of one choice of `m` distinct particles, for each `m`. The choice may depend on the
test function and on the precision. -/
theorem isKacChaotic_of_exists_embedding [OpensMeasurableSpace X]
    (hY : ∀ i k, AEMeasurable (Y i k) (P i)) (hexch : ∀ i, ExchangeableFamily (P i) (Y i))
    (h : ∀ (m : ℕ) (F : (Fin m → X) →ᵇ ℝ), ∀ ε > 0, ∀ᶠ i in l, ∃ e : Fin m ↪ κ i,
      |∫ ω, F (fun j => Y i (e j) ω) ∂P i - ∫ y, F y ∂(Measure.pi fun _ : Fin m => (ν : Measure X))|
        < ε) :
    IsKacChaotic P Y l ν := by
  refine (isKacChaotic_iff_tendsto_integral hY).2 fun m F => Metric.tendsto_nhds.2 fun ε hε => ?_
  refine eventually_comap.2 ((h m F ε hε).mono ?_)
  rintro _ ⟨e, he⟩ ⟨i, e'⟩ rfl
  rwa [Real.dist_eq, (hexch i).integral_comp_eq (hY i) e'.injective e.injective
    F.continuous.measurable.aestronglyMeasurable]

variable [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]

/-- **Convergence of the pair marginals implies convergence of the empirical measures.** Suppose
that the number of particles tends to infinity and that the joint law of two distinct particles
converges weakly to `ν ⊗ ν`, uniformly in the choice of the two particles. Then the empirical
measures converge to `ν` in probability. The particles need not be exchangeable. -/
theorem tendsto_measure_empiricalMeasure_notMem_nhds_of_pair [OpensMeasurableSpace X]
    (hY : ∀ i k, AEMeasurable (Y i k) (P i)) (hcard : Tendsto (fun i => Fintype.card (κ i)) l atTop)
    (h : TendstoInDistribution (fun (p : Σ i, Fin 2 ↪ κ i) ω j => Y p.1 (p.2 j) ω)
      (l.comap Sigma.fst) id (fun p => P p.1) (Measure.pi fun _ : Fin 2 => (ν : Measure X))) :
    ∀ U ∈ 𝓝 ν, Tendsto (fun i => P i {ω | empiricalMeasureOfFintype (fun k => Y i k ω) ∉ U})
      l (𝓝 0) := by
  rw [ProbabilityMeasure.tendsto_measure_notMem_nhds_iff_integral P
    (fun i ω => empiricalMeasureOfFintype fun k => Y i k ω)]
  intro f ε hε
  set c := ∫ x, f x ∂(ν : Measure X) with hc
  have hcf : |c| ≤ ‖f‖ := abs_integral_le_of_forall_abs_le _ f.norm_coe_le_norm
  let g : X →ᵇ ℝ := f - .const X c
  let G : (Fin 2 → X) →ᵇ ℝ :=
    g.compContinuous ⟨fun y => y 0, by fun_prop⟩ * g.compContinuous ⟨fun y => y 1, by fun_prop⟩
  have hG (y : Fin 2 → X) : G y = (f (y 0) - c) * (f (y 1) - c) := rfl
  have hG0 : ∫ y, G y ∂(Measure.pi fun _ : Fin 2 => (ν : Measure X)) = 0 := by
    have h2 := integral_fintype_prod_eq_pow (ι := Fin 2) (μ := (ν : Measure X)) fun x => f x - c
    simp only [Fin.prod_univ_two, integral_sub (f.integrable _) (integrable_const c),
      integral_const, probReal_univ, one_smul, ← hc, sub_self] at h2
    simpa [hG] using h2
  have hpair := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable aemeasurable_id).1 h G
  simp only [id_eq, hG0] at hpair
  have hsq : Tendsto (fun i => ∫ ω, (∫ x, f x ∂(empiricalMeasureOfFintype fun k => Y i k ω :
      Measure X) - c) ^ 2 ∂P i) l (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun i =>
      ha.trans_le (integral_nonneg fun ω => sq_nonneg _), fun δ hδ => ?_⟩
    have h1 := eventually_comap.1 (hpair.eventually (gt_mem_nhds (half_pos hδ)))
    have h2 : Tendsto (fun i => (2 * ‖f‖) ^ 2 / (Fintype.card (κ i) : ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hcard)
    filter_upwards [h1, h2.eventually (gt_mem_nhds (half_pos hδ))] with i hi1 hi2
    refine (integral_sq_integral_empiricalMeasure_sub_le (hY i) f.continuous.measurable
      f.norm_coe_le_norm hcf (half_pos hδ).le fun k k' hkk' => ?_).trans_lt (by linarith)
    exact (hi1 ⟨i, ⟨![k, k'], Matrix.injective_pair_iff_ne.2 hkk'⟩⟩ rfl).le
  have hm (i : ι) : MemLp (fun ω => ∫ x, f x ∂(empiricalMeasureOfFintype fun k => Y i k ω :
      Measure X) - c) 2 (P i) := by
    have hk (k : κ i) : AEMeasurable (fun ω => f (Y i k ω)) (P i) :=
      f.continuous.measurable.comp_aemeasurable (hY i k)
    refine .of_bound ?_ (‖f‖ + ‖f‖) (ae_of_all _ fun ω => (norm_sub_le _ _).trans
      (add_le_add ?_ hcf))
    · simp_rw [integral_empiricalMeasureOfFintype f.continuous.measurable.stronglyMeasurable]
      exact (by fun_prop : AEMeasurable _ (P i)).aestronglyMeasurable
    · exact abs_integral_le_of_forall_abs_le _ f.norm_coe_le_norm
  exact (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top).1
    (tendsto_measureReal_le_abs_of_tendsto_integral_sq (.of_forall hm) hsq hε)

/-- For exchangeable systems whose sizes tend to infinity, the mean of a bounded measurable function
of `m` distinct particles has the same limit as the mean of its integral against the `m`-th power of
the empirical measure. -/
theorem tendsto_integral_marginal_of_tendsto_integral_pi_empiricalMeasure {X : Type*}
    [MeasurableSpace X] {Y : ∀ i, κ i → Ω i → X} (hY : ∀ i k, AEMeasurable (Y i k) (P i))
    (hexch : ∀ i, ExchangeableFamily (P i) (Y i))
    (hcard : Tendsto (fun i => Fintype.card (κ i)) l atTop) {m : ℕ} {F : (Fin m → X) → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) {a : ℝ}
    (h : Tendsto (fun i => ∫ ω, ∫ y, F y ∂(Measure.pi fun _ : Fin m =>
      (empiricalMeasureOfFintype fun k => Y i k ω : Measure X)) ∂P i) l (𝓝 a)) :
    Tendsto (fun p : Σ i, Fin m ↪ κ i => ∫ ω, F (fun j => Y p.1 (p.2 j) ω) ∂P p.1)
      (l.comap Sigma.fst) (𝓝 a) := by
  have hfst : Tendsto (Sigma.fst : (Σ i, Fin m ↪ κ i) → ι) (l.comap Sigma.fst) l := tendsto_comap
  have h2 : Tendsto (fun i => 2 * C * (m * (m - 1) / (Fintype.card (κ i) : ℝ))) l (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp hcard)).const_mul (2 * C)
  refine tendsto_of_tendsto_of_dist (h.comp hfst)
    (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) (h2.comp hfst))
  rw [dist_comm]
  exact abs_integral_marginal_sub_integral_pi_empiricalMeasure_le (hY p.1) (hexch p.1) hF hC p.2

variable [PseudoMetrizableSpace X] [BorelSpace X]

/-- The integral of a bounded continuous function of `m` points against the `m`-th power of a
probability measure depends continuously on the measure, and is bounded. -/
private theorem exists_boundedContinuousFunction_eq_integral_pi {m : ℕ} (F : (Fin m → X) →ᵇ ℝ) :
    ∃ Φ : ProbabilityMeasure X →ᵇ ℝ, ∀ μ : ProbabilityMeasure X,
      Φ μ = ∫ y, F y ∂(Measure.pi fun _ : Fin m => (μ : Measure X)) :=
  ⟨.ofNormedAddCommGroup
    (fun μ => ∫ y, F y ∂(ProbabilityMeasure.pi fun _ : Fin m => μ).toMeasure)
    ((ProbabilityMeasure.continuous_integral F).comp
      (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id))) ‖F‖
    fun _ => abs_integral_le_of_forall_abs_le _ F.norm_coe_le_norm, fun _ => rfl⟩

/-- **Random limits of empirical measures.** Suppose that the systems are exchangeable, that the
number of particles tends to infinity, and that the empirical measures converge in distribution to a
random probability measure `η`. Then the joint law of `m` distinct particles converges weakly to the
mixture `E η^{⊗ m}`. For `η` deterministic this is chaos. -/
theorem tendsto_integral_marginal_of_tendstoInDistribution_empiricalMeasure
    [OpensMeasurableSpace (ProbabilityMeasure X)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {η : Ω' → ProbabilityMeasure X}
    (hY : ∀ i k, AEMeasurable (Y i k) (P i)) (hexch : ∀ i, ExchangeableFamily (P i) (Y i))
    (hcard : Tendsto (fun i => Fintype.card (κ i)) l atTop)
    (h : TendstoInDistribution (fun i ω => empiricalMeasureOfFintype fun k => Y i k ω) l η P P')
    {m : ℕ} (F : (Fin m → X) →ᵇ ℝ) :
    Tendsto (fun p : Σ i, Fin m ↪ κ i => ∫ ω, F (fun j => Y p.1 (p.2 j) ω) ∂P p.1)
      (l.comap Sigma.fst)
      (𝓝 (∫ ω, ∫ y, F y ∂(Measure.pi fun _ : Fin m => (η ω : Measure X)) ∂P')) := by
  obtain ⟨Φ, hΦ⟩ := exists_boundedContinuousFunction_eq_integral_pi F
  refine tendsto_integral_marginal_of_tendsto_integral_pi_empiricalMeasure hY hexch hcard
    F.continuous.measurable F.norm_coe_le_norm ?_
  simpa only [hΦ] using (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).1 h Φ

/-- **Convergence of the empirical measures implies chaos.** If the systems are exchangeable, their
sizes tend to infinity, and the empirical measures converge to `ν` in probability, then the systems
are chaotic with limit law `ν`. -/
theorem isKacChaotic_of_tendsto_empiricalMeasure (hY : ∀ i k, AEMeasurable (Y i k) (P i))
    (hexch : ∀ i, ExchangeableFamily (P i) (Y i))
    (hcard : Tendsto (fun i => Fintype.card (κ i)) l atTop)
    (h : ∀ U ∈ 𝓝 ν, Tendsto (fun i => P i {ω | empiricalMeasureOfFintype (fun k => Y i k ω) ∉ U})
      l (𝓝 0)) :
    IsKacChaotic P Y l ν := by
  refine (isKacChaotic_iff_tendsto_integral hY).2 fun m F => ?_
  obtain ⟨Φ, hΦ⟩ := exists_boundedContinuousFunction_eq_integral_pi F
  refine tendsto_integral_marginal_of_tendsto_integral_pi_empiricalMeasure hY hexch hcard
    F.continuous.measurable F.norm_coe_le_norm ?_
  simp only [← hΦ]
  refine tendsto_integral_of_tendsto_measure_notMem_nhds h Φ fun i => ?_
  simp only [hΦ, integral_pi_empiricalMeasureOfFintype _ F.continuous.measurable.stronglyMeasurable]
  have hu (u : Fin m → κ i) : AEMeasurable (fun ω => F fun j => Y i (u j) ω) (P i) :=
    F.continuous.measurable.comp_aemeasurable (by fun_prop)
  exact (by fun_prop : AEMeasurable _ (P i)).aestronglyMeasurable

/-- For exchangeable systems whose sizes tend to infinity, chaos with limit law `ν` is the
convergence of the empirical measures to `ν` in probability. -/
theorem isKacChaotic_iff_tendsto_empiricalMeasure
    (hY : ∀ i k, AEMeasurable (Y i k) (P i)) (hexch : ∀ i, ExchangeableFamily (P i) (Y i))
    (hcard : Tendsto (fun i => Fintype.card (κ i)) l atTop) :
    IsKacChaotic P Y l ν ↔
      ∀ U ∈ 𝓝 ν, Tendsto (fun i => P i {ω | empiricalMeasureOfFintype (fun k => Y i k ω) ∉ U})
        l (𝓝 0) :=
  ⟨fun h => tendsto_measure_empiricalMeasure_notMem_nhds_of_pair hY hcard (h 2),
    isKacChaotic_of_tendsto_empiricalMeasure hY hexch hcard⟩

/-- **The Sznitman–Tanaka theorem.** For exchangeable systems of particles whose sizes tend to
infinity, the following are equivalent:

1. the systems are chaotic with limit law `ν`: for every `m`, the joint law of `m` distinct
   particles converges weakly to `ν^{⊗ m}`;
2. the joint law of two distinct particles converges weakly to `ν ⊗ ν`;
3. every neighbourhood of `ν` contains the empirical measure with probability tending to one;
4. the empirical measures converge in law to the point mass at `ν`.

The measurability hypothesis on the space of probability measures is needed to state (4). It holds
if `X` is a Polish space. -/
theorem isKacChaotic_tfae [OpensMeasurableSpace (ProbabilityMeasure X)] {Ω' : Type*}
    [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (hY : ∀ i k, AEMeasurable (Y i k) (P i)) (hexch : ∀ i, ExchangeableFamily (P i) (Y i))
    (hcard : Tendsto (fun i => Fintype.card (κ i)) l atTop) (ν : ProbabilityMeasure X) :
    List.TFAE [IsKacChaotic P Y l ν,
      TendstoInDistribution (fun (p : Σ i, Fin 2 ↪ κ i) ω j => Y p.1 (p.2 j) ω)
        (l.comap Sigma.fst) id (fun p => P p.1) (Measure.pi fun _ : Fin 2 => (ν : Measure X)),
      ∀ U ∈ 𝓝 ν, Tendsto (fun i => P i {ω | empiricalMeasureOfFintype (fun k => Y i k ω) ∉ U})
        l (𝓝 0),
      TendstoInDistribution (fun i ω => empiricalMeasureOfFintype fun k => Y i k ω) l
        (fun _ : Ω' => ν) P P'] := by
  tfae_have 1 → 2 := fun h => h 2
  tfae_have 2 → 3 := tendsto_measure_empiricalMeasure_notMem_nhds_of_pair hY hcard
  tfae_have 3 → 1 := isKacChaotic_of_tendsto_empiricalMeasure hY hexch hcard
  tfae_have 3 ↔ 4 := (tendstoInDistribution_const_iff fun i =>
    measurable_empiricalMeasureOfFintype.comp_aemeasurable (by fun_prop)).symm
  tfae_finish

end Limit

section Coupling

/-- If two random vectors have coordinates at distance less than `ε` outside events of probability
at most `ε`, then the means of a bounded Lipschitz function of the two vectors are close. -/
theorem abs_integral_comp_sub_integral_comp_le {Ω J X : Type*} [Fintype J] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {W Z : Ω → J → X} (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) {g : (J → X) →ᵇ ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ j, P {ω | .ofReal ε ≤ edist (W ω j) (Z ω j)} ≤ .ofReal ε) :
    |∫ ω, g (W ω) ∂P - ∫ ω, g (Z ω) ∂P| ≤ (K + 2 * ‖g‖ * Fintype.card J) * ε := by
  set A : Set Ω := ⋃ j, {ω | .ofReal ε ≤ edist (W ω j) (Z ω j)} with hA_def
  have hint : ∀ {V : Ω → J → X}, AEMeasurable V P → Integrable (fun ω => g (V ω)) P := fun hV =>
    (g.integrable (P.map _)).comp_aemeasurable hV
  have hA : NullMeasurableSet A P := .iUnion fun j =>
    nullMeasurableSet_le aemeasurable_const (by fun_prop)
  have hPA : P.real A ≤ Fintype.card J * ε := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_iUnion_fintype_le P _).trans ?_)
    refine (Finset.sum_le_sum fun j _ => h j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
  have hpt : ∀ ω, ‖g (W ω) - g (Z ω)‖ ≤ K * ε + A.indicator (fun _ => 2 * ‖g‖) ω := fun ω => by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, two_mul]
      have := norm_sub_le_of_le (g.norm_coe_le_norm (W ω)) (g.norm_coe_le_norm (Z ω))
      have : 0 ≤ K * ε := by positivity
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero, ← dist_eq_norm]
      refine (hg.dist_le_mul _ _).trans ?_
      gcongr
      refine (dist_pi_le_iff hε.le).2 fun j => ?_
      have : ¬ ENNReal.ofReal ε ≤ edist (W ω j) (Z ω j) := fun hj => hω (Set.mem_iUnion.2 ⟨j, hj⟩)
      rw [not_le, edist_lt_ofReal] at this
      exact this.le
  have hind : Integrable (A.indicator fun _ => 2 * ‖g‖) P := (integrable_const _).indicator₀ hA
  calc |∫ ω, g (W ω) ∂P - ∫ ω, g (Z ω) ∂P|
    _ = ‖∫ ω, (g (W ω) - g (Z ω)) ∂P‖ := by
      rw [integral_sub (hint hW) (hint hZ), Real.norm_eq_abs]
    _ ≤ ∫ ω, (K * ε + A.indicator (fun _ => 2 * ‖g‖) ω) ∂P :=
      norm_integral_le_of_norm_le ((integrable_const _).add hind) (.of_forall hpt)
    _ = K * ε + P.real A * (2 * ‖g‖) := by
      rw [integral_add (integrable_const _) hind, integral_const, integral_indicator₀ hA,
        setIntegral_const]
      simp
    _ ≤ K * ε + (Fintype.card J * ε) * (2 * ‖g‖) := by gcongr
    _ = (K + 2 * ‖g‖ * Fintype.card J) * ε := by ring

/-- **Markov's inequality for a distance.** If the mean of the `p`-th power of the distance of two
random variables is at most `δ ^ (p + 1)`, then the distance is at least `δ` with probability at
most `δ`. -/
theorem measure_ofReal_le_edist_le {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [PseudoMetricSpace X] {W Z : Ω → X} {p : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω => dist (W ω) (Z ω) ^ p) P)
    (h : ∫ ω, dist (W ω) (Z ω) ^ p ∂P ≤ δ ^ (p + 1)) :
    P {ω | .ofReal δ ≤ edist (W ω) (Z ω)} ≤ .ofReal δ := by
  have hmark := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => by positivity) hint
    (δ ^ p)).trans (h.trans_eq (pow_succ δ p))
  have hsub : {ω | ENNReal.ofReal δ ≤ edist (W ω) (Z ω)} ⊆ {ω | δ ^ p ≤ dist (W ω) (Z ω) ^ p} :=
    fun ω hω => by
      rw [Set.mem_ofPred_eq, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hω
      exact pow_le_pow_left₀ hδ.le hω p
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left hmark (by positivity))

variable {ι X : Type*} {κ : ι → Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι}
  [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {Y : ∀ i, κ i → Ω i → X} {ν : ProbabilityMeasure X}

/-- **Chaos by coupling.** Let the systems `(Y i k)` be exchangeable. Suppose that for every `m` and
`ε > 0`, eventually, some `m` distinct particles of the system are close to `m` independent random
variables of law `ν`, defined on the same probability space: each distance is at least `ε` with
probability at most `ε`. Then the systems are chaotic with limit law `ν`. -/
theorem isKacChaotic_of_coupling (hY : ∀ i k, AEMeasurable (Y i k) (P i))
    (hexch : ∀ i, ExchangeableFamily (P i) (Y i))
    (h : ∀ m : ℕ, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in l, ∃ (e : Fin m ↪ κ i) (Z : Ω i → Fin m → X),
      AEMeasurable Z (P i) ∧ (P i).map Z = Measure.pi (fun _ => (ν : Measure X)) ∧
        ∀ j, P i {ω | ε ≤ edist (Y i (e j) ω) (Z ω j)} ≤ ε) :
    IsKacChaotic P Y l ν := by
  refine fun m => .of_forall_lipschitzWith_integral_tendsto (fun p => by fun_prop) aemeasurable_id
    fun g K hg => Metric.tendsto_nhds.2 fun δ hδ => ?_
  have hA : 0 < K + 2 * ‖g‖ * m + 1 := by positivity
  set ε : ℝ := δ / (K + 2 * ‖g‖ * m + 1) with hε
  refine eventually_comap.2 ((h m (.ofReal ε) (by positivity)).mono ?_)
  rintro _ ⟨e, Z, hZ, hZν, hYZ⟩ ⟨i, e'⟩ rfl
  have key := abs_integral_comp_sub_integral_comp_le (W := fun ω j => Y i (e j) ω) (by fun_prop) hZ
    hg (by positivity) hYZ
  rw [Real.dist_eq, (hexch i).integral_comp_eq (hY i) e'.injective e.injective
    g.continuous.measurable.aestronglyMeasurable]
  rw [← integral_map hZ g.continuous.measurable.aestronglyMeasurable, hZν] at key
  refine key.trans_lt ?_
  rw [Fintype.card_fin, hε, ← mul_div_assoc, div_lt_iff₀ hA]
  linarith

end Coupling

end ProbabilityTheory

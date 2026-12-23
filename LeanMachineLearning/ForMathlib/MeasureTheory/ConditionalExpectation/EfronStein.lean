/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.L2Projection
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ParametrizedL2
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Independence.CondExp

/-!
# The Efron-Stein inequality

`MeasureTheory.integral_sq_sub_integral_le_sum_pi`: for `φ` square integrable on a finite product
of probability spaces and any square integrable `ψ i` not depending on the coordinate `i`,
`Var φ ≤ ∑_i ∫ (φ - ψ i)²` (the usual choice of `ψ i` integrates out the coordinate `i`).

`MeasureTheory.variance_pi_le_sum_sq_of_abs_sub_le` is the bounded form: if `ψ i` does not depend on
the coordinate `i` and `|φ - ψ i| ≤ c i`, then `Var φ ≤ ∑_i (c i)²`, with no integrability
assumption.

`MeasureTheory.integral_sq_sub_integral_le_half_sum_integral_update` is the form with an
independent copy `X^{(i)}` of the `i`-th coordinate (Krzakala--Zdeborová, Theorem 8):
`Var φ ≤ ½ ∑_i 𝔼 (φ(X) - φ(X^{(i)}))²`. The file `EfronSteinLindeberg.lean` proves it a second time,
with the Lindeberg replacement of the notes.

`MeasureTheory.integral_sq_sub_integral_le_half_sum_of_sq_sub_le` is the form with a pointwise
cost: if `(φ ω - φ (update ω i c))² ≤ D i (ω i) c`, then `Var φ ≤ ½ ∑_i ∫ D i d(μ i × μ i)`.

`MeasureTheory.integral_sq_sub_integral_le_sum_of_abs_sub_update_le` is the form with a reset to a
fixed point: if `|φ ω - φ (update ω i (c i))| ≤ D i (ω i)`, then `Var φ ≤ ∑_i 𝔼 (D i)²`. The file
`EfronSteinThirdMoment.lean` bounds the third moment under the same hypothesis.

The proof goes through the martingale form `integral_sq_sub_integral_le_sum_of_condExp_eq`: for an
increasing family `F m` of σ-algebras, `F 0 = ⊥`, with `φ` measurable for `F n`, and `ψ m` whose
conditional expectations given `F (m + 1)` and `F m` agree, `Var φ ≤ ∑_{m < n} ∫ (φ - ψ m)²`. It
uses Pythagoras for nested conditional expectations
(`integral_sq_condExp_sub_condExp_of_le`) and the fact that adding an independent σ-algebra does
not change the conditional expectation (`ProbabilityTheory.Indep.condExp_sup_eq` in Tau Ceti).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} {C H : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ]


variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Efron-Stein inequality, martingale form.** Let `F` be an increasing family of σ-algebras
with `F 0 = ⊥` such that `φ` is `F n`-measurable, and let `ψ m` be square integrable functions
whose conditional expectations given `F (m + 1)` and `F m` agree. Then
`Var φ ≤ ∑_{m < n} ∫ (φ - ψ m)²`. -/
theorem integral_sq_sub_integral_le_sum_of_condExp_eq {F : ℕ → MeasurableSpace Ω}
    (hmono : Monotone F) (hF : ∀ m, F m ≤ m₀) (h0 : F 0 = ⊥) {n : ℕ} {φ : Ω → ℝ}
    (hφ : MemLp φ 2 μ) (hφn : AEStronglyMeasurable[F n] φ μ) {ψ : ℕ → Ω → ℝ}
    (hψ : ∀ m < n, MemLp (ψ m) 2 μ)
    (hcond : ∀ m < n, μ[ψ m | F (m + 1)] =ᵐ[μ] μ[ψ m | F m]) :
    ∫ ω, (φ ω - ∫ x, φ x ∂μ) ^ 2 ∂μ ≤ ∑ m ∈ Finset.range n, ∫ ω, (φ ω - ψ m ω) ^ 2 ∂μ := by
  have hφi : Integrable φ μ := hφ.integrable (by norm_num)
  set a : ℕ → ℝ := fun m => ∫ ω, (μ[φ | F m]) ω ^ 2 ∂μ with ha
  -- telescoping
  have hvar : ∫ ω, (φ ω - ∫ x, φ x ∂μ) ^ 2 ∂μ = a n - a 0 := by
    have h1 : a n = ∫ ω, φ ω ^ 2 ∂μ :=
      integral_congr_ae ((condExp_of_aestronglyMeasurable' (hF n) hφn hφi).mono fun ω h => by
        simp only [h])
    have h2 : a 0 = (∫ ω, φ ω ∂μ) ^ 2 := by
      simp only [ha, h0, condExp_bot]
      simp
    rw [h1, h2]
    have := variance_eq_sub hφ
    rw [variance_eq_integral hφ.aemeasurable] at this
    exact this
  have hstep : ∀ m < n, a (m + 1) - a m ≤ ∫ ω, (φ ω - ψ m ω) ^ 2 ∂μ := by
    intro m hm
    have hψi : Integrable (ψ m) μ := (hψ m hm).integrable (by norm_num)
    have hg : MemLp (φ - ψ m) 2 μ := hφ.sub (hψ m hm)
    have hgi : Integrable (φ - ψ m) μ := hg.integrable (by norm_num)
    have hm1 : F m ≤ F (m + 1) := hmono (Nat.le_succ m)
    have e1 : ∫ ω, (μ[φ | F (m + 1)] ω - μ[φ | F m] ω) ^ 2 ∂μ = a (m + 1) - a m :=
      integral_sq_condExp_sub_condExp_of_le hm1 (hF _) hφ
    have e2 : ∫ ω, (μ[φ - ψ m | F (m + 1)] ω - μ[φ - ψ m | F m] ω) ^ 2 ∂μ =
        ∫ ω, (μ[φ | F (m + 1)] ω - μ[φ | F m] ω) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [condExp_sub hφi hψi (F (m + 1)), condExp_sub hφi hψi (F m),
        hcond m hm] with ω h1 h2 h3
      simp only [Pi.sub_apply] at h1 h2
      rw [h1, h2, h3]; ring_nf
    have e3 := integral_sq_condExp_sub_condExp_of_le hm1 (hF _) hg
    have e4 : ∫ ω, μ[φ - ψ m | F (m + 1)] ω ^ 2 ∂μ ≤ ∫ ω, (φ ω - ψ m ω) ^ 2 ∂μ := by
      have h1 := integral_sq_condExp_le_of_le (hF (m + 1)) (le_refl m₀) hg
      have h2 : ∫ ω, μ[φ - ψ m | m₀] ω ^ 2 ∂μ = ∫ ω, (φ ω - ψ m ω) ^ 2 ∂μ :=
        integral_congr_ae ((condExp_of_aestronglyMeasurable' (le_refl m₀)
          hg.aestronglyMeasurable hgi).mono fun ω h => by simp only [h, Pi.sub_apply])
      exact h1.trans_eq h2
    have e5 : 0 ≤ ∫ ω, μ[φ - ψ m | F m] ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    linarith
  rw [hvar]
  calc a n - a 0 = ∑ m ∈ Finset.range n, (a (m + 1) - a m) := (Finset.sum_range_sub a n).symm
    _ ≤ _ := Finset.sum_le_sum fun m hm => hstep m (Finset.mem_range.1 hm)


section Pi

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Efron-Stein inequality for a product measure.** Let `φ` be square integrable on
`∏ i, Ω i` with the product of the probability measures `μ i`, and let `ψ i` be square integrable
functions that do not depend on the coordinate `i` (they are measurable for the σ-algebra of the
other coordinates). Then `Var φ ≤ ∑_i ∫ (φ - ψ i)²`. The best choice of `ψ i` integrates out the
coordinate `i`; any other choice gives a larger right-hand side. -/
theorem integral_sq_sub_integral_le_sum_pi {φ : (∀ i, Ω i) → ℝ} (hφ : MemLp φ 2 (Measure.pi μ))
    {ψ : ι → (∀ i, Ω i) → ℝ}
    (hψm : ∀ i, StronglyMeasurable[⨆ j, ⨆ (_ : j ≠ i),
      MeasurableSpace.comap (fun ω : ∀ i, Ω i => ω j) inferInstance] (ψ i))
    (hψ : ∀ i, MemLp (ψ i) 2 (Measure.pi μ)) :
    ∫ ω, (φ ω - ∫ x, φ x ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤
      ∑ i, ∫ ω, (φ ω - ψ i ω) ^ 2 ∂Measure.pi μ := by
  set P := Measure.pi μ with hP
  set n := Fintype.card ι with hn
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let ev : ι → MeasurableSpace (∀ i, Ω i) := fun j =>
    MeasurableSpace.comap (fun ω : ∀ i, Ω i => ω j) inferInstance
  let F : ℕ → MeasurableSpace (∀ i, Ω i) := fun m => ⨆ k : Fin n, ⨆ (_ : (k : ℕ) < m), ev (e k)
  have hev : ∀ j, ev j ≤ MeasurableSpace.pi := fun j => (measurable_pi_apply j).comap_le
  have hFle : ∀ m, F m ≤ MeasurableSpace.pi := fun m =>
    iSup_le fun k => iSup_le fun _ => hev _
  have hmono : Monotone F := fun m m' h =>
    iSup_mono fun k => iSup_mono' fun hk => ⟨hk.trans_le h, le_rfl⟩
  have h0 : F 0 = ⊥ := by simp [F]
  have hFn : F n = MeasurableSpace.pi := by
    refine le_antisymm (hFle n) ?_
    refine iSup_le fun j => ?_
    refine le_iSup_of_le (e.symm j) (le_iSup_of_le (e.symm j).isLt ?_)
    simp [ev, e]
  have hindep : ∀ i : ι, Indep (ev i) (⨆ j, ⨆ (_ : j ≠ i), ev j) P := fun i => by
    have hI : iIndepFun (fun j (ω : ∀ i, Ω i) => ω j) P :=
      iIndepFun_pi (X := fun j => (id : Ω j → Ω j)) fun j => aemeasurable_id
    have := indep_iSup_of_disjoint (m := fun j => MeasurableSpace.comap
      (fun ω : ∀ i, Ω i => ω j) inferInstance) hev hI (S := {i}) (T := {j | j ≠ i})
      (by simp [Set.disjoint_singleton_left])
    simpa using this
  let ψ' : ℕ → (∀ i, Ω i) → ℝ := fun m => if h : m < n then ψ (e ⟨m, h⟩) else 0
  have hψ'm : ∀ m < n, MemLp (ψ' m) 2 P := fun m hm => by
    simp only [ψ', hm, ↓reduceDIte]; exact hψ _
  have hcond : ∀ m < n, P[ψ' m | F (m + 1)] =ᵐ[P] P[ψ' m | F m] := by
    intro m hm
    have hFs : F (m + 1) = F m ⊔ ev (e ⟨m, hm⟩) := by
      refine le_antisymm ?_ (sup_le (hmono (Nat.le_succ m))
        (le_iSup_of_le ⟨m, hm⟩ (le_iSup_of_le (Nat.lt_succ_self m) le_rfl)))
      refine iSup_le fun k => iSup_le fun hk => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | heq
      · exact le_sup_of_le_left (le_iSup_of_le k (le_iSup_of_le hlt le_rfl))
      · have : k = ⟨m, hm⟩ := Fin.ext heq
        subst this
        exact le_sup_right
    have hFH : F m ≤ ⨆ j, ⨆ (_ : j ≠ e ⟨m, hm⟩), ev j := by
      refine iSup_le fun k => iSup_le fun hk => ?_
      refine le_iSup_of_le (e k) (le_iSup_of_le ?_ le_rfl)
      intro h
      have := e.injective h
      simp [Fin.ext_iff] at this
      omega
    simp only [ψ', hm, ↓reduceDIte]
    rw [hFs]
    exact (hindep _).symm.condExp_sup_eq hFH (iSup_le fun j => iSup_le fun _ => hev _) (hev _)
      (hψm _).aestronglyMeasurable
  have key := integral_sq_sub_integral_le_sum_of_condExp_eq hmono hFle h0 hφ
    (by rw [hFn]; exact hφ.aestronglyMeasurable) hψ'm hcond
  refine key.trans_eq ?_
  rw [Finset.sum_range (fun m => ∫ ω, (φ ω - ψ' m ω) ^ 2 ∂P)]
  rw [← Equiv.sum_comp e (fun i => ∫ ω, (φ ω - ψ i ω) ^ 2 ∂P)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ψ', k.isLt]

end Pi

section Reset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] in
/-- **Resetting the coordinate `i` forgets it.** The map `ω ↦ update ω i c` is measurable from the
σ-algebra generated by the coordinates other than `i` to the product σ-algebra. -/
theorem measurable_update_const (i : ι) (c : Ω i) :
    Measurable[⨆ j, ⨆ (_ : j ≠ i), MeasurableSpace.comap (fun ω : ∀ i, Ω i => ω j) inferInstance,
      MeasurableSpace.pi] fun ω : ∀ i, Ω i => Function.update ω i c := by
  refine @measurable_pi_iff _ _ _ (⨆ j, ⨆ (_ : j ≠ i),
    MeasurableSpace.comap (fun ω : ∀ i, Ω i => ω j) inferInstance) _ _ |>.2 fun k => ?_
  by_cases hk : k = i
  · subst hk; simp only [Function.update_self]; exact measurable_const
  · simp only [Function.update_of_ne hk]
    refine Measurable.mono (measurable_iff_comap_le.2 le_rfl) ?_ le_rfl
    exact le_iSup_of_le k (le_iSup_of_le hk le_rfl)

/-- **Efron-Stein with a reset coordinate.** For a bounded measurable `Φ` on a product of
probability spaces and any points `c i`,
`Var Φ ≤ ∑_i ∫ (Φ ω - Φ (update ω i (c i)))²`: the comparison function resets the coordinate `i`. -/
theorem integral_sq_sub_integral_le_sum_update {Φ : (∀ i, Ω i) → ℝ} (hΦ : Measurable Φ) {B : ℝ}
    (hB : ∀ ω, |Φ ω| ≤ B) (c : ∀ i, Ω i) :
    ∫ ω, (Φ ω - ∫ x, Φ x ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤
      ∑ i, ∫ ω, (Φ ω - Φ (Function.update ω i (c i))) ^ 2 ∂Measure.pi μ := by
  have hmem : ∀ ψ : (∀ i, Ω i) → ℝ, Measurable ψ → (∀ ω, |ψ ω| ≤ B) →
      MemLp ψ 2 (Measure.pi μ) := fun ψ hψ hb =>
    MemLp.of_bound hψ.aestronglyMeasurable B (ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs] using hb ω)
  refine integral_sq_sub_integral_le_sum_pi μ (hmem Φ hΦ hB)
    (ψ := fun i ω => Φ (Function.update ω i (c i))) (fun i => ?_) (fun i => hmem _ ?_ fun ω => hB _)
  · exact (hΦ.comp (measurable_update_const i (c i))).stronglyMeasurable
  · exact hΦ.comp (measurable_update_left)

/-- **Efron-Stein with leave-one-out approximations.** If, for every coordinate `i`, a measurable
`ψ i` that does not depend on the coordinate `i` is uniformly within `c i` of `φ`, then
`Var φ ≤ ∑_i (c i)²` under the product measure. No integrability is assumed: when `φ` is not square
integrable, its variance is `0` by convention. -/
theorem variance_pi_le_sum_sq_of_abs_sub_le {φ : (∀ i, Ω i) → ℝ} (hφ : Measurable φ)
    {ψ : ι → (∀ i, Ω i) → ℝ} (hψ : ∀ i, Measurable (ψ i))
    (hψi : ∀ i ω c, ψ i (Function.update ω i c) = ψ i ω) {c : ι → ℝ}
    (hc : ∀ i ω, |φ ω - ψ i ω| ≤ c i) :
    Var[φ; Measure.pi μ] ≤ ∑ i, c i ^ 2 := by
  by_cases hL : MemLp φ 2 (Measure.pi μ)
  swap
  · rw [variance_of_not_memLp hφ.aestronglyMeasurable hL]
    positivity
  have hb : ∀ i, MemLp (fun ω => φ ω - ψ i ω) 2 (Measure.pi μ) := fun i =>
    MemLp.of_bound (hφ.sub (hψ i)).aestronglyMeasurable (c i)
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hc i ω)
  rw [variance_eq_integral hφ.aemeasurable]
  refine (integral_sq_sub_integral_le_sum_pi μ hL (ψ := ψ) (fun i => ?_)
    (fun i => (hL.sub (hb i)).ae_eq (ae_of_all _ fun ω => by simp))).trans
    (Finset.sum_le_sum fun i _ => ?_)
  · obtain ⟨c₀⟩ : Nonempty (Ω i) := (μ i).nonempty_of_neZero
    rw [show ψ i = ψ i ∘ fun ω => Function.update ω i c₀ from funext fun ω => (hψi i ω c₀).symm]
    exact ((hψ i).comp (measurable_update_const i c₀)).stronglyMeasurable
  · refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const (c i ^ 2))
      (ae_of_all _ fun ω => ?_)).trans_eq (by simp)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc i ω) 2

/-- **Efron-Stein, coordinatewise form.** The variance of a bounded measurable `Φ` on a product of
probability spaces is at most the sum over `i` of the average over the other coordinates of the
average over the coordinate `i` of `(Φ (ω with ω i := c) - Φ (ω with ω i := c₀ i))²`. -/
theorem integral_sq_sub_integral_le_sum_integral_update {Φ : (∀ i, Ω i) → ℝ} (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ ω, |Φ ω| ≤ B) (c₀ : ∀ i, Ω i) :
    ∫ ω, (Φ ω - ∫ x, Φ x ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤
      ∑ i, ∫ ω, ∫ c, (Φ (Function.update ω i c) - Φ (Function.update ω i (c₀ i))) ^ 2 ∂μ i
        ∂Measure.pi μ := by
  refine (integral_sq_sub_integral_le_sum_update μ hΦ hB c₀).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hint : Integrable (fun ω => (Φ ω - Φ (Function.update ω i (c₀ i))) ^ 2) (Measure.pi μ) := by
    refine Integrable.of_bound ((hΦ.sub (hΦ.comp measurable_update_left)).pow_const 2
      |>.aestronglyMeasurable) ((2 * B) ^ 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := abs_sub (Φ ω) (Φ (Function.update ω i (c₀ i)))
    have h2 : |Φ ω - Φ (Function.update ω i (c₀ i))| ≤ 2 * B := by
      linarith [hB ω, hB (Function.update ω i (c₀ i))]
    nlinarith [abs_nonneg (Φ ω - Φ (Function.update ω i (c₀ i))),
      sq_abs (Φ ω - Φ (Function.update ω i (c₀ i)))]
  have h := integral_pi_update_eq_integral_update μ i (μ i)
    (f := fun ω => (Φ ω - Φ (Function.update ω i (c₀ i))) ^ 2) (by simpa using hint)
  simp only [Function.update_eq_self] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Function.update_idem]

end Reset

section Independent

open Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] in
/-- The partial integral over the coordinate `i` of a measurable function is measurable. -/
theorem measurable_integral_update {φ : (∀ i, Ω i) → ℝ} (hφ : Measurable φ) (i : ι) :
    Measurable fun ω => ∫ c, φ (Function.update ω i c) ∂μ i :=
  ((hφ.comp measurable_update').stronglyMeasurable.integral_prod_right' (ν := μ i)).measurable

/-- **The conditional variance in the coordinate `i` is half the mean squared difference with an
independent copy.** With `ψ ω = ∫ φ (update ω i c) ∂μ i` the average over the coordinate `i`,
`𝔼 (φ - ψ)² = ½ 𝔼 (φ(X) - φ(X^{(i)}))²` where `X^{(i)}` has an independent `μ i`-distributed
`i`-th coordinate. -/
theorem integral_sq_sub_integral_update_eq {φ : (∀ i, Ω i) → ℝ} (hφm : Measurable φ)
    (hφ : MemLp φ 2 (Measure.pi μ)) (i : ι) :
    ∫ ω, (φ ω - ∫ c, φ (update ω i c) ∂μ i) ^ 2 ∂Measure.pi μ =
      2⁻¹ * ∫ ω, ∫ c, (φ ω - φ (update ω i c)) ^ 2 ∂μ i ∂Measure.pi μ := by
  set P := Measure.pi μ with hP
  set ψ : (∀ i, Ω i) → ℝ := fun ω => ∫ c, φ (update ω i c) ∂μ i with hψ
  have hψm : Measurable ψ := measurable_integral_update μ hφm i
  have hf : Measurable fun p : (∀ i, Ω i) × Ω i => φ (update p.1 i p.2) :=
    hφm.comp measurable_update'
  have hf2 : Integrable (fun p : (∀ i, Ω i) × Ω i => φ (update p.1 i p.2) ^ 2) (P.prod (μ i)) :=
    integrable_update_pi μ i hφ.integrable_sq
  have hψ2 : Integrable (fun ω => ψ ω ^ 2) P :=
    (integrable_sq_integral_prod (μV := P) (μX := μ i) hf hf2).1
  have hψmem : MemLp ψ 2 P := (memLp_two_iff_integrable_sq hψm.aestronglyMeasurable).2 hψ2
  have hψinv : ∀ ω c, ψ (update ω i c) = ψ ω := fun ω c => by simp [hψ, update_idem]
  have hsec : ∀ᵐ ω ∂P, MemLp (fun c => φ (update ω i c)) 2 (μ i) := by
    filter_upwards [hf2.prod_right_ae] with ω hω
    exact (memLp_two_iff_integrable_sq (hf.comp measurable_prodMk_left).aestronglyMeasurable).2 hω
  have hvar : ∀ᵐ ω ∂P, ∫ c, (φ (update ω i c) - ψ ω) ^ 2 ∂μ i =
      2⁻¹ * ∫ c, ∫ c', (φ (update ω i c) - φ (update ω i c')) ^ 2 ∂μ i ∂μ i := by
    filter_upwards [hsec] with ω hg
    have h1 := integral_prod_sq_sub_eq_two_mul_variance hg
    have hi : Integrable (fun z : Ω i × Ω i => (φ (update ω i z.1) - φ (update ω i z.2)) ^ 2)
        ((μ i).prod (μ i)) := by
      simpa only [Pi.sub_apply, Pi.pow_apply] using
        ((hg.comp_fst (μ i)).sub (hg.comp_snd (μ i))).integrable_sq
    have hgm : Measurable fun c => φ (update ω i c) := hf.comp measurable_prodMk_left
    rw [integral_prod _ hi, variance_eq_integral hgm.aemeasurable] at h1
    simp only at h1
    rw [h1]
    ring
  have hint : Integrable (fun ω => (φ ω - ψ ω) ^ 2) P := (hφ.sub hψmem).integrable_sq
  have hA : MemLp (fun p : (∀ i, Ω i) × Ω i => φ p.1) 2 (P.prod (μ i)) := hφ.comp_fst (μ i)
  have hB : MemLp (fun p : (∀ i, Ω i) × Ω i => φ (update p.1 i p.2)) 2 (P.prod (μ i)) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2
  have hH := (hA.sub hB).integrable_sq
  have hF : Integrable (fun ω => ∫ c, (φ ω - φ (update ω i c)) ^ 2 ∂μ i) P := by
    simpa only [Pi.sub_apply, Pi.pow_apply] using hH.integral_prod_left
  rw [integral_pi_eq_integral_update μ i hint, integral_pi_eq_integral_update μ i hF]
  simp only [hψinv, update_idem]
  rw [integral_congr_ae (hvar.mono fun ω h => h), integral_const_mul]

/-- **Efron-Stein inequality** (Krzakala--Zdeborová, Theorem 8, Exercise 2.1). For a square
integrable `φ` on a finite product of probability spaces, with `X^{(i)}` the vector `X` whose
`i`-th coordinate is replaced by an independent copy,
`Var φ ≤ ½ ∑_i 𝔼 (φ(X) - φ(X^{(i)}))²`. -/
theorem integral_sq_sub_integral_le_half_sum_integral_update {φ : (∀ i, Ω i) → ℝ}
    (hφm : Measurable φ) (hφ : MemLp φ 2 (Measure.pi μ)) :
    ∫ ω, (φ ω - ∫ x, φ x ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤
      2⁻¹ * ∑ i, ∫ ω, ∫ c, (φ ω - φ (Function.update ω i c)) ^ 2 ∂μ i ∂Measure.pi μ := by
  have hψ : ∀ i, MemLp (fun ω => ∫ c, φ (Function.update ω i c) ∂μ i) 2 (Measure.pi μ) := fun i =>
    (memLp_two_iff_integrable_sq (measurable_integral_update μ hφm i).aestronglyMeasurable).2
      (integrable_sq_integral_prod (μV := Measure.pi μ) (μX := μ i)
        (hφm.comp measurable_update') (integrable_update_pi μ i hφ.integrable_sq)).1
  refine (integral_sq_sub_integral_le_sum_pi μ hφ
    (ψ := fun i ω => ∫ c, φ (Function.update ω i c) ∂μ i) (fun i => ?_) hψ).trans_eq ?_
  · obtain ⟨c₀⟩ : Nonempty (Ω i) := (μ i).nonempty_of_neZero
    have : (fun ω => ∫ c, φ (Function.update ω i c) ∂μ i) =
        (fun ω => ∫ c, φ (Function.update ω i c) ∂μ i) ∘ fun ω => Function.update ω i c₀ :=
      funext fun ω => by simp [Function.update_idem]
    rw [this]
    exact ((measurable_integral_update μ hφm i).comp
      (measurable_update_const i c₀)).stronglyMeasurable
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => integral_sq_sub_integral_update_eq μ hφm hφ i

/-- A pointwise cost `D (ω i) c` of resetting the coordinate `i` to `c` bounds the mean square
change `∫ ω, ∫ c, (φ ω - φ (update ω i c))² ∂μ i ∂Measure.pi μ` by `∫ D d(μ i × μ i)`. -/
private theorem integral_integral_sq_sub_update_le {φ : (∀ i, Ω i) → ℝ} {i : ι}
    {D : Ω i → Ω i → ℝ}
    (hD : ∀ ω c, (φ ω - φ (Function.update ω i c)) ^ 2 ≤ D (ω i) c)
    (hDi : Integrable (fun p : Ω i × Ω i => D p.1 p.2) ((μ i).prod (μ i))) :
    ∫ ω, ∫ c, (φ ω - φ (Function.update ω i c)) ^ 2 ∂μ i ∂Measure.pi μ ≤
      ∫ p, D p.1 p.2 ∂(μ i).prod (μ i) := by
  have hmp := measurePreserving_eval μ i
  have hG : Integrable (fun x => ∫ c, D x c ∂μ i) (μ i) := hDi.integral_prod_left
  calc ∫ ω, ∫ c, (φ ω - φ (Function.update ω i c)) ^ 2 ∂μ i ∂Measure.pi μ
      ≤ ∫ ω, ∫ c, D (ω i) c ∂μ i ∂Measure.pi μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun c => sq_nonneg _)
          (hmp.integrable_comp_of_integrable hG) ?_
        filter_upwards [hmp.quasiMeasurePreserving.ae hDi.prod_right_ae] with ω hω
        exact integral_mono_of_nonneg (ae_of_all _ fun c => sq_nonneg _) hω
          (ae_of_all _ fun c => hD ω c)
    _ = ∫ x, ∫ c, D x c ∂μ i ∂μ i := by
        exact integral_comp_eval (μ := μ) (f := fun x => ∫ c, D x c ∂μ i) hG.aestronglyMeasurable
    _ = ∫ p, D p.1 p.2 ∂(μ i).prod (μ i) := (integral_prod _ hDi).symm

/-- **The Efron-Stein inequality with a bound for the reset of each coordinate.** If the reset of
the coordinate `i` to the point `c i` changes `φ` by at most `D i (ω i)`, then the variance of `φ`
is at most `∑ i, 𝔼 (D i) ^ 2`. -/
theorem integral_sq_sub_integral_le_sum_of_abs_sub_update_le {φ : (∀ i, Ω i) → ℝ}
    (hφ : Measurable φ) (hφ2 : MemLp φ 2 (Measure.pi μ)) (c : ∀ i, Ω i) {D : ∀ i, Ω i → ℝ}
    (hD : ∀ i ω, |φ ω - φ (Function.update ω i (c i))| ≤ D i (ω i))
    (hD2 : ∀ i, MemLp (D i) 2 (μ i)) :
    ∫ ω, (φ ω - ∫ x, φ x ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤ ∑ i, ∫ t, D i t ^ 2 ∂μ i := by
  have hd (i : ι) : MemLp (fun ω => φ ω - φ (Function.update ω i (c i))) 2 (Measure.pi μ) :=
    ((hD2 i).comp_measurePreserving (measurePreserving_eval μ i)).mono'
      (hφ.sub (hφ.comp measurable_update_left)).aestronglyMeasurable (.of_forall fun ω => hD i ω)
  refine (integral_sq_sub_integral_le_sum_pi μ hφ2 (ψ := fun i ω => φ (Function.update ω i (c i)))
    (fun i => (hφ.comp (measurable_update_const i (c i))).stronglyMeasurable) (fun i =>
      (hφ2.sub (hd i)).ae_eq (.of_forall fun ω => sub_sub_cancel _ _))).trans
        (Finset.sum_le_sum fun i _ => ?_)
  rw [← integral_comp_eval (μ := μ) (f := fun t => D i t ^ 2)
    (hD2 i).integrable_sq.aestronglyMeasurable]
  exact integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
    ((measurePreserving_eval μ i).integrable_comp_of_integrable (hD2 i).integrable_sq)
    (.of_forall fun ω => sq_le_sq' (by linarith [abs_le.1 (hD i ω)]) (abs_le.1 (hD i ω)).2)

/-- **Efron-Stein with a pointwise cost.** If resetting the coordinate `i` of `ω` to `c` changes
`φ` by a square at most `D i (ω i) c`, which depends only on the old and the new value of that
coordinate, then `Var φ ≤ ½ ∑_i ∫ D i d(μ i × μ i)`. -/
theorem integral_sq_sub_integral_le_half_sum_of_sq_sub_le {φ : (∀ i, Ω i) → ℝ}
    (hφm : Measurable φ) (hφ : MemLp φ 2 (Measure.pi μ)) {D : ∀ i, Ω i → Ω i → ℝ}
    (hD : ∀ i ω c, (φ ω - φ (Function.update ω i c)) ^ 2 ≤ D i (ω i) c)
    (hDi : ∀ i, Integrable (fun p : Ω i × Ω i => D i p.1 p.2) ((μ i).prod (μ i))) :
    ∫ ω, (φ ω - ∫ x, φ x ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤
      2⁻¹ * ∑ i, ∫ p, D i p.1 p.2 ∂(μ i).prod (μ i) := by
  refine (integral_sq_sub_integral_le_half_sum_integral_update μ hφm hφ).trans ?_
  gcongr with i
  exact integral_integral_sq_sub_update_le μ (hD i) (hDi i)

end Independent

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SplitDifference
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedFreshCoordinate
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedSecondOrder
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance

/-!
# A fresh field centered at its mean: second-order cavity estimates

Let `a ∼ κ ω` be a configuration whose law depends on an environment `ω ∼ P`, `ξ ∼ ν` a fresh
coordinate, and `F ω a ξ` a bounded field felt by the fresh coordinate. Let `G ξ` be its mean,
`∫ ω, ∫ a, F ω a ξ ∂κ ω ∂P = G ξ`. Replacing `F` by `G` costs only the second moment of the
fluctuation `F - G`, not its first absolute moment, because the first-order term of the expansion
averages out exactly:

* `MeasureTheory.abs_integral_log_integral_integral_exp_sub_le`: the environment average of the
  log-partition function, `|𝔼_ω log 𝔼_ξ ⟨e^F⟩_ω - log 𝔼_ξ e^G| ≤ (e^{2B}/2) S`;
* `MeasureTheory.abs_integral_integral_tilted_prod_sub_le`: the environment average of the joint
  Gibbs law of `(a, ξ)` restricted to an observable `f(ξ)` of the fresh coordinate,
  `|𝔼_ω ⟨f⟩_{ω, F} - ⟨f⟩_G| ≤ 3 e^{4B} ‖f‖_∞ S`,

where `|F| ≤ B` and `S` bounds `𝔼_ω ⟨(F - G)²⟩_ω` for every `ξ`.
`MeasureTheory.abs_integral_integral_sub_integral_le` adds a quenched variable `z` on which every
quantity may depend.

These are the model-free cores of the `K/N` rate for the cavity steps (5.100) and the first moment
of the empirical field in Talagrand's Section 5.5 (Exercise 5.5.9); the first-order analogue is
`abs_integral_integral_log_sub_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {Ω α Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ξ]

/-- A kernel average of a jointly measurable observable with an extra parameter is jointly
measurable in the environment and the parameter. -/
theorem measurable_integral_kernel_param {β : Type*} [MeasurableSpace β] {κ : Kernel Ω α}
    [IsSFiniteKernel κ] {f : Ω → β → α → ℝ}
    (hf : Measurable fun p : (Ω × β) × α => f p.1.1 p.1.2 p.2) :
    Measurable fun p : Ω × β => ∫ a, f p.1 p.2 a ∂κ p.1 := by
  have := (hf.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Kernel.prodMkRight β κ)).measurable
  simpa only [Kernel.prodMkRight_apply] using this

variable {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel Ω α} [IsMarkovKernel κ]

/-- **Fubini for a kernel environment and a fresh coordinate.** For a bounded jointly measurable
`H`, averaging `H ω a ξ` over `(a, ξ) ∼ κ ω ⊗ ν'` and then over `ω` is averaging over `ω` and
`a ∼ κ ω` first and then over `ξ ∼ ν'`. -/
theorem integral_integral_kernel_prod_comm {ν' : Measure Ξ} [IsProbabilityMeasure ν']
    {H : Ω → α → Ξ → ℝ} (hH : Measurable fun p : (Ω × α) × Ξ => H p.1.1 p.1.2 p.2) {C : ℝ}
    (hHb : ∀ ω a ξ, |H ω a ξ| ≤ C) :
    ∫ ω, ∫ x, H ω x.1 x.2 ∂((κ ω).prod ν') ∂P = ∫ ξ, ∫ ω, ∫ a, H ω a ξ ∂κ ω ∂P ∂ν' := by
  have hprod (ω : Ω) :
      ∫ x, H ω x.1 x.2 ∂((κ ω).prod ν') = ∫ a, ∫ ξ, H ω a ξ ∂ν' ∂κ ω :=
    integral_prod _ (Integrable.of_bound (hH.comp (measurable_const.prodMk measurable_fst
      |>.prodMk measurable_snd)).aestronglyMeasurable C (ae_of_all _ fun x => hHb _ _ _))
  simp_rw [hprod]
  exact integral_integral_integral_kernel_comm hH hHb

/-- **A two-level variance is at most any two-level second moment.** If `m` is the
environment average of the kernel average of a bounded measurable `X`, then
`𝔼_ω ⟨(X - m)²⟩_ω ≤ 𝔼_ω ⟨(X - t)²⟩_ω` for every constant `t`: the iterated averages are averages
against `P ⊗ₘ κ` (`integral_sub_integral_sq_le_integral_sub_const_sq`). -/
theorem integral_integral_sq_sub_le_of_integral_integral_eq {X : Ω → α → ℝ}
    (hX : Measurable (Function.uncurry X)) {C : ℝ} (hXb : ∀ ω a, |X ω a| ≤ C) {m : ℝ}
    (hm : ∫ ω, ∫ a, X ω a ∂κ ω ∂P = m) (t : ℝ) :
    ∫ ω, ∫ a, (X ω a - m) ^ 2 ∂κ ω ∂P ≤ ∫ ω, ∫ a, (X ω a - t) ^ 2 ∂κ ω ∂P := by
  have hint (s : ℝ) : Integrable (fun p : Ω × α => (X p.1 p.2 - s) ^ 2) (P ⊗ₘ κ) :=
    Integrable.of_bound ((hX.sub_const s).pow_const 2).aestronglyMeasurable ((C + |s|) ^ 2)
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
          (add_le_add (hXb _ _) le_rfl)) 2)
  have hmean : ∫ p, X p.1 p.2 ∂(P ⊗ₘ κ) = m := by
    rw [Measure.integral_compProd (f := fun p : Ω × α => X p.1 p.2)
      (Integrable.of_bound hX.aestronglyMeasurable C (ae_of_all _ fun p => hXb p.1 p.2)), hm]
  rw [← Measure.integral_compProd (hint m), ← Measure.integral_compProd (hint t), ← hmean]
  exact integral_sub_integral_sq_le_integral_sub_const_sq hX.aestronglyMeasurable t

/-- Integrals against `κ ω ⊗ ν'` of a jointly measurable observable are measurable in `ω`. -/
theorem measurable_integral_kernel_prod {ν' : Measure Ξ} [IsProbabilityMeasure ν']
    {g : Ω → α × Ξ → ℝ} (hg : Measurable fun p : Ω × (α × Ξ) => g p.1 p.2) :
    Measurable fun ω => ∫ x, g ω x ∂((κ ω).prod ν') := by
  have := (hg.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ ×ₖ Kernel.const Ω ν')).measurable
  simpa only [Kernel.prod_apply, Kernel.const_apply] using this

/-- Integrals against `κ ω ⊗ ν'` of an observable with an extra parameter `z` are jointly
measurable in `(ω, z)`. -/
theorem measurable_integral_kernel_prod_param {β : Type*} [MeasurableSpace β] {ν' : Measure Ξ}
    [IsProbabilityMeasure ν'] {g : Ω × β → α × Ξ → ℝ}
    (hg : Measurable fun p : (Ω × β) × (α × Ξ) => g p.1 p.2) :
    Measurable fun p : Ω × β => ∫ x, g p x ∂((κ p.1).prod ν') := by
  have := (hg.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Kernel.prodMkRight β (κ ×ₖ Kernel.const Ω ν'))).measurable
  simpa only [Kernel.prodMkRight_apply, Kernel.prod_apply, Kernel.const_apply] using this

/-- Integrals against the tilts of `κ ω ⊗ ν'` by a potential depending on an extra parameter `z`
are jointly measurable in `(ω, z)`. -/
theorem measurable_integral_tilted_kernel_prod_param {β : Type*} [MeasurableSpace β]
    {ν' : Measure Ξ} [IsProbabilityMeasure ν'] {e Y : Ω × β → α × Ξ → ℝ}
    (he : Measurable fun p : (Ω × β) × (α × Ξ) => e p.1 p.2)
    (hY : Measurable fun p : (Ω × β) × (α × Ξ) => Y p.1 p.2) :
    Measurable fun p : Ω × β => ∫ x, Y p x ∂(((κ p.1).prod ν').tilted (e p)) := by
  have := (Kernel.stronglyMeasurable_integral_tilted
    (Kernel.prodMkRight β (κ ×ₖ Kernel.const Ω ν')) he hY.stronglyMeasurable).measurable
  simpa only [Kernel.prodMkRight_apply, Kernel.prod_apply, Kernel.const_apply] using this

/-- **Adding a quenched variable.** If for every value `z` of a quenched variable the
environment average `∫ ω, L ω z ∂P` is within `ε` of `L₀ z`, then so are their averages over
`z ∼ ρ`, for jointly measurable bounded `L` and measurable `L₀`. -/
theorem abs_integral_integral_sub_integral_le {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    [IsProbabilityMeasure ρ] {L : Ω → Z → ℝ} (hL : Measurable (Function.uncurry L)) {C : ℝ}
    (hLb : ∀ ω z, |L ω z| ≤ C) {L₀ : Z → ℝ} (hL₀ : Measurable L₀) {ε : ℝ}
    (h : ∀ z, |∫ ω, L ω z ∂P - L₀ z| ≤ ε) :
    |∫ ω, ∫ z, L ω z ∂ρ ∂P - ∫ z, L₀ z ∂ρ| ≤ ε := by
  have hi : Integrable (Function.uncurry L) (P.prod ρ) :=
    Integrable.of_bound hL.aestronglyMeasurable C (ae_of_all _ fun p => hLb p.1 p.2)
  have hLz : Measurable fun z => ∫ ω, L ω z ∂P :=
    hL.stronglyMeasurable.integral_prod_left'.measurable
  have hb (z : Z) : |∫ ω, L ω z ∂P| ≤ C := abs_integral_le_of_forall_abs_le P fun ω => hLb ω z
  have hL₀b (z : Z) : |L₀ z| ≤ C + ε := by
    have := abs_sub_abs_le_abs_sub (L₀ z) (∫ ω, L ω z ∂P)
    rw [abs_sub_comm] at this
    linarith [h z, hb z]
  rw [integral_integral_swap hi, ← integral_sub (Integrable.of_bound hLz.aestronglyMeasurable C
    (ae_of_all _ hb)) (Integrable.of_bound hL₀.aestronglyMeasurable (C + ε) (ae_of_all _ hL₀b))]
  exact abs_integral_le_of_forall_abs_le ρ h

section Centered

variable {ν : Measure Ξ} [IsProbabilityMeasure ν] {F : Ω → α → Ξ → ℝ}
  (hF : Measurable fun p : (Ω × α) × Ξ => F p.1.1 p.1.2 p.2) {B : ℝ}
  (hFb : ∀ ω a ξ, |F ω a ξ| ≤ B) {G : Ξ → ℝ}
  (hG : ∀ ξ, ∫ ω, ∫ a, F ω a ξ ∂κ ω ∂P = G ξ)

include hF hFb hG in
/-- The mean `G` of a bounded measurable field is measurable and bounded by the same constant. -/
theorem measurable_and_abs_le_of_integral_integral_eq : Measurable G ∧ ∀ ξ, |G ξ| ≤ B := by
  have hm : Measurable fun p : Ω × Ξ => ∫ a, F p.1 a p.2 ∂κ p.1 :=
    measurable_integral_kernel_param (f := fun ω ξ a => F ω a ξ)
      (hF.comp (by fun_prop : Measurable fun p : (Ω × Ξ) × α => ((p.1.1, p.2), p.1.2)))
  refine ⟨?_, fun ξ => ?_⟩
  · rw [show G = fun ξ => ∫ ω, ∫ a, F ω a ξ ∂κ ω ∂P from funext fun ξ => (hG ξ).symm]
    exact hm.stronglyMeasurable.integral_prod_left'.measurable
  · rw [← hG ξ]
    exact abs_integral_le_of_forall_abs_le P fun ω =>
      abs_integral_le_of_forall_abs_le (κ ω) fun a => hFb ω a ξ

include hF hFb hG in
/-- **The first-order term of a centered fresh field vanishes.** For any law `ν'` of the fresh
coordinate and a bounded measurable `h`, the environment average of `⟨h(ξ) (F - G)⟩` under
`κ ω ⊗ ν'` is zero. -/
theorem integral_integral_kernel_prod_mul_sub_eq_zero {ν' : Measure Ξ} [IsProbabilityMeasure ν']
    {h : Ξ → ℝ} (hh : Measurable h) {C : ℝ} (hhb : ∀ ξ, |h ξ| ≤ C) :
    ∫ ω, ∫ x, h x.2 * (F ω x.1 x.2 - G x.2) ∂((κ ω).prod ν') ∂P = 0 := by
  obtain ⟨hGm, hGb⟩ := measurable_and_abs_le_of_integral_integral_eq hF hFb hG
  have hC : 0 ≤ C := (abs_nonneg _).trans (hhb (ν'.nonempty_of_neZero.some))
  rw [integral_integral_kernel_prod_comm (H := fun ω a ξ => h ξ * (F ω a ξ - G ξ))
    ((hh.comp measurable_snd).mul (hF.sub (hGm.comp measurable_snd))) (C := C * (B + B))
    fun ω a ξ => by
      rw [abs_mul]
      exact mul_le_mul (hhb ξ) ((abs_sub _ _).trans (add_le_add (hFb _ _ _) (hGb ξ)))
        (abs_nonneg _) hC]
  refine (integral_congr_ae (ae_of_all _ fun ξ => ?_)).trans (integral_zero _ _)
  have hin (ω : Ω) : Integrable (fun a => F ω a ξ) (κ ω) :=
    Integrable.of_bound (hF.comp (measurable_const.prodMk measurable_id |>.prodMk
      measurable_const)).aestronglyMeasurable B (ae_of_all _ fun a => hFb _ _ _)
  have hout : Integrable (fun ω => ∫ a, F ω a ξ ∂κ ω) P :=
    Integrable.of_bound ((measurable_integral_kernel_param (f := fun ω ξ a => F ω a ξ)
      (hF.comp (by fun_prop : Measurable fun p : (Ω × Ξ) × α => ((p.1.1, p.2), p.1.2)))).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (ae_of_all _ fun ω => abs_integral_le_of_forall_abs_le (κ ω) fun a => hFb ω a ξ)
  have hinner (ω : Ω) : ∫ a, (F ω a ξ - G ξ) ∂κ ω = ∫ a, F ω a ξ ∂κ ω - G ξ := by
    rw [integral_sub (hin ω) (integrable_const _), integral_const, probReal_univ, one_smul]
  simp_rw [integral_const_mul, hinner]
  rw [integral_sub hout (integrable_const _), integral_const, probReal_univ, one_smul, hG ξ,
    sub_self, mul_zero]

include hF hFb hG in
/-- The second moment of the fluctuation `F - G` under `κ ω ⊗ ν'`, averaged over `ω`, is bounded
by any bound `S` on its environment-averaged second moment at each `ξ`. -/
theorem integral_integral_kernel_prod_sq_sub_le {ν' : Measure Ξ} [IsProbabilityMeasure ν']
    {S : ℝ} (hS : ∀ ξ, ∫ ω, ∫ a, (F ω a ξ - G ξ) ^ 2 ∂κ ω ∂P ≤ S) :
    ∫ ω, ∫ x, (F ω x.1 x.2 - G x.2) ^ 2 ∂((κ ω).prod ν') ∂P ≤ S := by
  obtain ⟨hGm, hGb⟩ := measurable_and_abs_le_of_integral_integral_eq hF hFb hG
  rw [integral_integral_kernel_prod_comm (H := fun ω a ξ => (F ω a ξ - G ξ) ^ 2)
    ((hF.sub (hGm.comp measurable_snd)).pow_const 2) (C := (B + B) ^ 2) fun ω a ξ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hFb _ _ _) (hGb ξ))) 2]
  simpa using integral_mono_of_nonneg (μ := ν') (ae_of_all _ fun ξ =>
    integral_nonneg fun ω => integral_nonneg fun a => sq_nonneg _) (integrable_const S)
    (ae_of_all _ hS)

include hF hFb hG in
/-- **Second-order cavity estimate for a log-partition function.** If the fresh field `F` is
bounded by `B` and centered at `G` (`𝔼_ω ⟨F⟩_ω = G`), then
`|𝔼_ω log 𝔼_ξ ⟨e^F⟩_ω - log 𝔼_ξ e^G| ≤ (e^{2B}/2) S`, where `S` bounds `𝔼_ω ⟨(F - G)²⟩_ω` at
every `ξ`. Proof: `log 𝔼_ξ ⟨e^F⟩_ω = log 𝔼_ξ e^G + log ⟨e^{F-G}⟩_{κ ω ⊗ ν_G}` with `ν_G` the law
`ν` tilted by `G`; the second term is `⟨F - G⟩ + O(⟨(F-G)²⟩)` by
`abs_log_integral_exp_sub_integral_le`, and the first-order term averages out over `ω`. -/
theorem abs_integral_log_integral_integral_exp_sub_le {S : ℝ}
    (hS : ∀ ξ, ∫ ω, ∫ a, (F ω a ξ - G ξ) ^ 2 ∂κ ω ∂P ≤ S) :
    |∫ ω, Real.log (∫ ξ, ∫ a, Real.exp (F ω a ξ) ∂κ ω ∂ν) ∂P -
      Real.log (∫ ξ, Real.exp (G ξ) ∂ν)| ≤ Real.exp (2 * B) / 2 * S := by
  obtain ⟨hGm, hGb⟩ := measurable_and_abs_le_of_integral_integral_eq hF hFb hG
  have hB : 0 ≤ B := (abs_nonneg _).trans (hGb (ν.nonempty_of_neZero.some))
  have hGi : Integrable (fun ξ => Real.exp (G ξ)) ν :=
    integrable_exp_of_ae_le hGm.aemeasurable (ae_of_all _ fun ξ => (le_abs_self _).trans (hGb ξ))
  set ν' := ν.tilted G
  have : IsProbabilityMeasure ν' := isProbabilityMeasure_tilted hGi
  -- the fluctuation and its moments
  set A : Ω → α × Ξ → ℝ := fun ω x => F ω x.1 x.2 - G x.2 with hAdef
  have hAm : Measurable fun p : Ω × (α × Ξ) => A p.1 p.2 :=
    (hF.comp (by fun_prop : Measurable fun p : Ω × (α × Ξ) => ((p.1, p.2.1), p.2.2))).sub
      (hGm.comp (by fun_prop))
  have hAb (ω : Ω) (x : α × Ξ) : |A ω x| ≤ 2 * B :=
    (abs_sub _ _).trans ((add_le_add (hFb _ _ _) (hGb _)).trans_eq (two_mul B).symm)
  have hAsec (ω : Ω) : Measurable (A ω) := hAm.comp (measurable_const.prodMk measurable_id)
  -- the splitting of the log-partition function
  have hsplit (ω : Ω) : Real.log (∫ ξ, ∫ a, Real.exp (F ω a ξ) ∂κ ω ∂ν) =
      Real.log (∫ ξ, Real.exp (G ξ) ∂ν) + Real.log (∫ x, Real.exp (A ω x) ∂((κ ω).prod ν')) := by
    have hFω : Measurable fun x : Ξ × α => F ω x.2 x.1 :=
      hF.comp (by fun_prop : Measurable fun x : Ξ × α => ((ω, x.2), x.1))
    have hea : Integrable (fun x : Ξ × α => Real.exp (G x.1 + (F ω x.2 x.1 - G x.1)))
        (ν.prod (κ ω)) := by
      simp only [add_sub_cancel]
      exact integrable_exp_of_ae_le hFω.aemeasurable
        (ae_of_all _ fun x => (le_abs_self _).trans (hFb _ _ _))
    have h := log_integral_exp_prod_add_sub_log_integral_exp (μ := ν) (ν := κ ω) (e := G)
      (a := fun x : Ξ × α => F ω x.2 x.1 - G x.1) hGi hea
    simp only [add_sub_cancel] at h hea
    rw [integral_prod _ hea] at h
    have hAi : Integrable (fun x => Real.exp (A ω x)) ((κ ω).prod ν') :=
      integrable_exp_of_ae_le (hAsec ω).aemeasurable
        (ae_of_all _ fun x => (le_abs_self _).trans (hAb ω x))
    rw [eq_add_of_sub_eq' h, integral_prod _ hAi]
  simp_rw [hsplit]
  rw [integral_add (integrable_const _), integral_const, probReal_univ, one_smul,
    add_sub_cancel_left]
  swap
  · refine Integrable.of_bound ((measurable_integral_kernel_prod (ν' := ν')
      (g := fun ω x => Real.exp (A ω x)) hAm.exp).log).aestronglyMeasurable (2 * B)
      (ae_of_all _ fun ω => ?_)
    exact abs_log_integral_exp_le_of_ae_abs_le (hAsec ω).aemeasurable (ae_of_all _ (hAb ω))
  -- first and second moments of the fluctuation
  have hY : ∫ ω, ∫ x, A ω x ∂((κ ω).prod ν') ∂P = 0 := by
    simpa only [one_mul] using integral_integral_kernel_prod_mul_sub_eq_zero hF hFb hG
      (ν' := ν') (h := fun _ => (1 : ℝ)) measurable_const (C := 1) fun _ => by norm_num
  have hW : ∫ ω, ∫ x, A ω x ^ 2 ∂((κ ω).prod ν') ∂P ≤ S :=
    integral_integral_kernel_prod_sq_sub_le hF hFb hG hS
  have hX (ω : Ω) : |Real.log (∫ x, Real.exp (A ω x) ∂((κ ω).prod ν')) -
      ∫ x, A ω x ∂((κ ω).prod ν')| ≤ Real.exp (2 * B) / 2 * ∫ x, A ω x ^ 2 ∂((κ ω).prod ν') :=
    abs_log_integral_exp_sub_integral_le (hAsec ω).aemeasurable (ae_of_all _ (hAb ω))
  have hYi : Integrable (fun ω => ∫ x, A ω x ∂((κ ω).prod ν')) P :=
    Integrable.of_bound (measurable_integral_kernel_prod hAm).aestronglyMeasurable (2 * B)
      (ae_of_all _ fun ω => abs_integral_le_of_forall_abs_le _ (hAb ω))
  have hWi : Integrable (fun ω => ∫ x, A ω x ^ 2 ∂((κ ω).prod ν')) P :=
    Integrable.of_bound (measurable_integral_kernel_prod (hAm.pow_const 2)).aestronglyMeasurable
      ((2 * B) ^ 2) (ae_of_all _ fun ω => abs_integral_le_of_forall_abs_le _ fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hAb ω x) 2)
  have hXi : Integrable (fun ω => Real.log (∫ x, Real.exp (A ω x) ∂((κ ω).prod ν'))) P :=
    Integrable.of_bound ((measurable_integral_kernel_prod (ν' := ν')
      (g := fun ω x => Real.exp (A ω x)) hAm.exp).log).aestronglyMeasurable (2 * B)
      (ae_of_all _ fun ω =>
        abs_log_integral_exp_le_of_ae_abs_le (hAsec ω).aemeasurable (ae_of_all _ (hAb ω)))
  have e : ∫ ω, Real.log (∫ x, Real.exp (A ω x) ∂((κ ω).prod ν')) ∂P =
      ∫ ω, (Real.log (∫ x, Real.exp (A ω x) ∂((κ ω).prod ν')) -
        ∫ x, A ω x ∂((κ ω).prod ν')) ∂P := by
    rw [integral_sub hXi hYi, hY, sub_zero]
  rw [e]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (hXi.sub hYi).abs (hWi.const_mul _) hX).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hW (by positivity)

include hF hFb hG in
/-- **Second-order cavity estimate for an observable of the fresh coordinate.** If the fresh
field `F` is bounded by `B` and centered at `G` (`𝔼_ω ⟨F⟩_ω = G`), then the environment average of
the joint Gibbs law of `(a, ξ)` (the law `κ ω ⊗ ν` tilted by `F`) gives an observable `f(ξ)` of
the fresh coordinate the average `⟨f⟩_G` under `ν` tilted by `G`, up to `3 e^{4B} ‖f‖_∞ S`, where
`S` bounds `𝔼_ω ⟨(F - G)²⟩_ω` at every `ξ`. Proof: the joint law is `κ ω ⊗ ν_G` tilted by
`F - G`; expand with `abs_integral_tilted_sub_sub_covariance_le`, and the covariance averages out
over `ω`. -/
theorem abs_integral_integral_tilted_prod_sub_le {S : ℝ}
    (hS : ∀ ξ, ∫ ω, ∫ a, (F ω a ξ - G ξ) ^ 2 ∂κ ω ∂P ≤ S) {f : Ξ → ℝ} (hf : Measurable f)
    {Bf : ℝ} (hfb : ∀ ξ, |f ξ| ≤ Bf) :
    |∫ ω, ∫ x, f x.2 ∂(((κ ω).prod ν).tilted fun x => F ω x.1 x.2) ∂P -
      ∫ ξ, f ξ ∂(ν.tilted G)| ≤ 3 * Real.exp (4 * B) * Bf * S := by
  obtain ⟨hGm, hGb⟩ := measurable_and_abs_le_of_integral_integral_eq hF hFb hG
  have hB : 0 ≤ B := (abs_nonneg _).trans (hGb (ν.nonempty_of_neZero.some))
  have hBf : 0 ≤ Bf := (abs_nonneg _).trans (hfb (ν.nonempty_of_neZero.some))
  have hGi : Integrable (fun ξ => Real.exp (G ξ)) ν :=
    integrable_exp_of_ae_le hGm.aemeasurable (ae_of_all _ fun ξ => (le_abs_self _).trans (hGb ξ))
  set ν' := ν.tilted G
  have : IsProbabilityMeasure ν' := isProbabilityMeasure_tilted hGi
  set A : Ω → α × Ξ → ℝ := fun ω x => F ω x.1 x.2 - G x.2 with hAdef
  have hAm : Measurable fun p : Ω × (α × Ξ) => A p.1 p.2 :=
    (hF.comp (by fun_prop : Measurable fun p : Ω × (α × Ξ) => ((p.1, p.2.1), p.2.2))).sub
      (hGm.comp (by fun_prop))
  have hAb (ω : Ω) (x : α × Ξ) : |A ω x| ≤ 2 * B :=
    (abs_sub _ _).trans ((add_le_add (hFb _ _ _) (hGb _)).trans_eq (two_mul B).symm)
  have hAsec (ω : Ω) : Measurable (A ω) := hAm.comp (measurable_const.prodMk measurable_id)
  have hFm' : Measurable fun p : Ω × (α × Ξ) => F p.1 p.2.1 p.2.2 :=
    hF.comp (by fun_prop : Measurable fun p : Ω × (α × Ξ) => ((p.1, p.2.1), p.2.2))
  have hfm : Measurable fun x : α × Ξ => f x.2 := hf.comp measurable_snd
  -- measurability of the averages under the joint law
  have hTm : Measurable fun ω => ∫ x, f x.2 ∂(((κ ω).prod ν).tilted fun x => F ω x.1 x.2) := by
    have := (Kernel.stronglyMeasurable_integral_tilted (κ ×ₖ Kernel.const Ω ν)
      (e := fun ω x => F ω x.1 x.2) (Y := fun _ x => f x.2) hFm'
      (hfm.comp measurable_snd).stronglyMeasurable).measurable
    simpa only [Kernel.prod_apply, Kernel.const_apply] using this
  -- the joint law is the tilt of `κ ω ⊗ ν_G` by the fluctuation
  have htilt (ω : Ω) : (((κ ω).prod ν).tilted fun x => F ω x.1 x.2) =
      ((κ ω).prod ν').tilted (A ω) := by
    have h1 : (κ ω).prod ν' = ((κ ω).prod ν).tilted fun x => G x.2 := by
      have := Measure.tilted_prod_tilted (μ := κ ω) (ν := ν) (f := fun _ => (0 : ℝ)) (g := G)
      simpa only [tilted_const, zero_add] using this
    have hGi' : Integrable (fun x : α × Ξ => Real.exp (G x.2)) ((κ ω).prod ν) :=
      integrable_exp_of_ae_le (hGm.comp measurable_snd).aemeasurable
        (ae_of_all _ fun x => (le_abs_self _).trans (hGb _))
    rw [h1, tilted_tilted hGi']
    congr 1
    funext x
    simp only [Pi.add_apply, hAdef]
    ring
  simp_rw [htilt]
  simp_rw [htilt] at hTm
  -- the expansion at each environment
  set mf := ∫ ξ, f ξ ∂ν'
  have hmf (ω : Ω) : ∫ x, f x.2 ∂((κ ω).prod ν') = mf := by
    rw [integral_prod _ (Integrable.of_bound hfm.aestronglyMeasurable Bf
      (ae_of_all _ fun x => hfb _))]
    simp only [integral_const, probReal_univ, one_smul, mf]
  have hL2 (ω : Ω) := abs_integral_tilted_sub_sub_covariance_le (μ := (κ ω).prod ν')
    hfm.aestronglyMeasurable (ae_of_all _ fun x => hfb x.2) (hAsec ω).aemeasurable
    (ae_of_all _ (hAb ω))
  simp_rw [hmf] at hL2
  -- first and second moments of the fluctuation
  have hY : ∫ ω, ∫ x, A ω x ∂((κ ω).prod ν') ∂P = 0 := by
    simpa only [one_mul] using integral_integral_kernel_prod_mul_sub_eq_zero hF hFb hG
      (ν' := ν') (h := fun _ => (1 : ℝ)) measurable_const (C := 1) fun _ => by norm_num
  have hfY : ∫ ω, ∫ x, f x.2 * A ω x ∂((κ ω).prod ν') ∂P = 0 :=
    integral_integral_kernel_prod_mul_sub_eq_zero hF hFb hG hf hfb
  have hW : ∫ ω, ∫ x, A ω x ^ 2 ∂((κ ω).prod ν') ∂P ≤ S :=
    integral_integral_kernel_prod_sq_sub_le hF hFb hG hS
  have hYi : Integrable (fun ω => ∫ x, A ω x ∂((κ ω).prod ν')) P :=
    Integrable.of_bound (measurable_integral_kernel_prod hAm).aestronglyMeasurable (2 * B)
      (ae_of_all _ fun ω => abs_integral_le_of_forall_abs_le _ (hAb ω))
  have hfYi : Integrable (fun ω => ∫ x, f x.2 * A ω x ∂((κ ω).prod ν')) P :=
    Integrable.of_bound (measurable_integral_kernel_prod
      ((hfm.comp measurable_snd).mul hAm)).aestronglyMeasurable (Bf * (2 * B))
      (ae_of_all _ fun ω => abs_integral_le_of_forall_abs_le _ fun x => by
        rw [abs_mul]; exact mul_le_mul (hfb _) (hAb ω x) (abs_nonneg _) hBf)
  have hWi : Integrable (fun ω => ∫ x, A ω x ^ 2 ∂((κ ω).prod ν')) P :=
    Integrable.of_bound (measurable_integral_kernel_prod (hAm.pow_const 2)).aestronglyMeasurable
      ((2 * B) ^ 2) (ae_of_all _ fun ω => abs_integral_le_of_forall_abs_le _ fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hAb ω x) 2)
  have hTi : Integrable (fun ω => ∫ x, f x.2 ∂(((κ ω).prod ν').tilted (A ω))) P :=
    Integrable.of_bound hTm.aestronglyMeasurable Bf (ae_of_all _ fun ω => by
      have : IsProbabilityMeasure (((κ ω).prod ν').tilted (A ω)) :=
        isProbabilityMeasure_tilted_of_ae_le (hAsec ω).aemeasurable
          (ae_of_all _ fun x => (le_abs_self _).trans (hAb ω x))
      exact abs_integral_le_of_forall_abs_le _ fun x => hfb x.2)
  set Cov : Ω → ℝ := fun ω => ∫ x, f x.2 * A ω x ∂((κ ω).prod ν') -
    mf * ∫ x, A ω x ∂((κ ω).prod ν')
  have hCi : Integrable Cov P := hfYi.sub (hYi.const_mul mf)
  have hC0 : ∫ ω, Cov ω ∂P = 0 := by
    simp only [Cov]
    rw [integral_sub hfYi (hYi.const_mul mf), integral_const_mul, hfY, hY, mul_zero, sub_zero]
  have e : ∫ ω, ∫ x, f x.2 ∂(((κ ω).prod ν').tilted (A ω)) ∂P - mf =
      ∫ ω, (∫ x, f x.2 ∂(((κ ω).prod ν').tilted (A ω)) - mf - Cov ω) ∂P := by
    have hTi' : Integrable
        (fun ω => ∫ x, f x.2 ∂(((κ ω).prod ν').tilted (A ω)) - mf) P :=
      hTi.sub (integrable_const mf)
    rw [integral_sub hTi' hCi, hC0, sub_zero, integral_sub hTi (integrable_const mf),
      integral_const, probReal_univ, one_smul]
  rw [e]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((hTi.sub (integrable_const mf)).sub hCi).abs
    (hWi.const_mul (3 * Real.exp (4 * B) * Bf)) fun ω => ?_).trans ?_
  · have := hL2 ω
    rw [show 2 * (2 * B) = 4 * B by ring] at this
    exact this
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hW (by positivity)

end Centered

section Quenched

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
  {ν : Measure Ξ} [IsProbabilityMeasure ν] {F : Ω → α → Z → Ξ → ℝ}
  (hF : Measurable fun p : ((Ω × α) × Z) × Ξ => F p.1.1.1 p.1.1.2 p.1.2 p.2) {B : ℝ}
  (hFb : ∀ ω a z ξ, |F ω a z ξ| ≤ B) {G : Z → Ξ → ℝ}
  (hG : ∀ z ξ, ∫ ω, ∫ a, F ω a z ξ ∂κ ω ∂P = G z ξ) {S : ℝ}
  (hS : ∀ z ξ, ∫ ω, ∫ a, (F ω a z ξ - G z ξ) ^ 2 ∂κ ω ∂P ≤ S)

include hF hFb hG in
/-- The mean field `G z ξ` of a quenched fresh field is jointly measurable and bounded. -/
theorem measurable_and_abs_le_of_integral_integral_eq_param :
    Measurable (Function.uncurry G) ∧ ∀ z ξ, |G z ξ| ≤ B := by
  obtain ⟨hm, hb⟩ := measurable_and_abs_le_of_integral_integral_eq (κ := κ) (P := P)
    (F := fun ω a (p : Z × Ξ) => F ω a p.1 p.2) (G := fun p => G p.1 p.2)
    (hF.comp (by fun_prop : Measurable fun p : (Ω × α) × (Z × Ξ) =>
      (((p.1.1, p.1.2), p.2.1), p.2.2))) (fun ω a p => hFb ω a p.1 p.2) fun p => hG p.1 p.2
  exact ⟨hm, fun z ξ => hb (z, ξ)⟩

include hF hFb hG hS in
/-- **Second-order cavity estimate for a quenched log-partition function.** The version of
`abs_integral_log_integral_integral_exp_sub_le` with a quenched variable `z ∼ ρ` of the fresh
coordinate, on which the field, its mean `G` and the moment bound may depend:
`|𝔼_ω 𝔼_z log 𝔼_ξ ⟨e^F⟩_ω - 𝔼_z log 𝔼_ξ e^G| ≤ (e^{2B}/2) S`. This is the second-order
counterpart of `abs_integral_integral_log_sub_le`. -/
theorem abs_integral_integral_log_integral_integral_exp_sub_le :
    |∫ ω, ∫ z, Real.log (∫ ξ, ∫ a, Real.exp (F ω a z ξ) ∂κ ω ∂ν) ∂ρ ∂P -
      ∫ z, Real.log (∫ ξ, Real.exp (G z ξ) ∂ν) ∂ρ| ≤ Real.exp (2 * B) / 2 * S := by
  obtain ⟨hGm, -⟩ := measurable_and_abs_le_of_integral_integral_eq_param hF hFb hG
  have hin : Measurable fun p : Ω × (Z × Ξ) => ∫ a, Real.exp (F p.1 a p.2.1 p.2.2) ∂κ p.1 :=
    measurable_integral_kernel_param (f := fun ω (q : Z × Ξ) a => Real.exp (F ω a q.1 q.2))
      (hF.comp (by fun_prop : Measurable fun p : (Ω × (Z × Ξ)) × α =>
        (((p.1.1, p.2), p.1.2.1), p.1.2.2))).exp
  refine abs_integral_integral_sub_integral_le (C := B) ?_ (fun ω z => ?_) ?_ fun z =>
    abs_integral_log_integral_integral_exp_sub_le (ν := ν)
      (hF.comp (by fun_prop : Measurable fun p : (Ω × α) × Ξ => (((p.1.1, p.1.2), z), p.2)))
      (fun ω a ξ => hFb ω a z ξ) (fun ξ => hG z ξ) fun ξ => hS z ξ
  · exact ((hin.comp (by fun_prop : Measurable fun p : (Ω × Z) × Ξ => (p.1.1, (p.1.2, p.2)))
      ).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.log
  · have hFs : Measurable fun x : Ξ × α => F ω x.2 z x.1 :=
      hF.comp (by fun_prop : Measurable fun x : Ξ × α => (((ω, x.2), z), x.1))
    have hi : Integrable (fun x : Ξ × α => Real.exp (F ω x.2 z x.1)) (ν.prod (κ ω)) :=
      integrable_exp_of_ae_le hFs.aemeasurable
        (ae_of_all _ fun x => (le_abs_self _).trans (hFb _ _ _ _))
    change |Real.log (∫ ξ, ∫ a, Real.exp (F ω a z ξ) ∂κ ω ∂ν)| ≤ B
    rw [← integral_prod _ hi]
    exact abs_log_integral_exp_le_of_ae_abs_le hFs.aemeasurable (ae_of_all _ fun x => hFb _ _ _ _)
  · exact (hGm.exp.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.log

include hF hFb hG hS in
/-- **Second-order cavity estimate for a quenched observable of the fresh coordinate.** The
version of `abs_integral_integral_tilted_prod_sub_le` with a quenched variable `z ∼ ρ` of the
fresh coordinate, on which the field, its mean `G`, the observable `f` and the moment bound may
depend. -/
theorem abs_integral_integral_integral_tilted_prod_sub_le {f : Z → Ξ → ℝ}
    (hf : Measurable (Function.uncurry f)) {Bf : ℝ} (hfb : ∀ z ξ, |f z ξ| ≤ Bf) :
    |∫ ω, ∫ z, ∫ x, f z x.2 ∂(((κ ω).prod ν).tilted fun x => F ω x.1 z x.2) ∂ρ ∂P -
      ∫ z, ∫ ξ, f z ξ ∂(ν.tilted (G z)) ∂ρ| ≤ 3 * Real.exp (4 * B) * Bf * S := by
  obtain ⟨hGm, -⟩ := measurable_and_abs_le_of_integral_integral_eq_param hF hFb hG
  refine abs_integral_integral_sub_integral_le (C := Bf) ?_ (fun ω z => ?_) ?_ fun z =>
    abs_integral_integral_tilted_prod_sub_le (ν := ν)
      (hF.comp (by fun_prop : Measurable fun p : (Ω × α) × Ξ => (((p.1.1, p.1.2), z), p.2)))
      (fun ω a ξ => hFb ω a z ξ) (fun ξ => hG z ξ) (fun ξ => hS z ξ)
      (hf.comp (measurable_const.prodMk measurable_id)) fun ξ => hfb z ξ
  · exact measurable_integral_tilted_kernel_prod_param (κ := κ) (ν' := ν)
      (e := fun p x => F p.1 x.1 p.2 x.2) (Y := fun p x => f p.2 x.2)
      (hF.comp (by fun_prop : Measurable fun p : (Ω × Z) × (α × Ξ) =>
        (((p.1.1, p.2.1), p.1.2), p.2.2)))
      (hf.comp (by fun_prop : Measurable fun p : (Ω × Z) × (α × Ξ) => (p.1.2, p.2.2)))
  · have : IsProbabilityMeasure (((κ ω).prod ν).tilted fun x => F ω x.1 z x.2) :=
      isProbabilityMeasure_tilted_of_ae_le
        (hF.comp (by fun_prop : Measurable fun x : α × Ξ => (((ω, x.1), z), x.2))).aemeasurable
        (ae_of_all _ fun x => (le_abs_self _).trans (hFb _ _ _ _))
    exact abs_integral_le_of_forall_abs_le _ fun x => hfb z x.2
  · exact (stronglyMeasurable_integral_tilted_dep (μ := ν) (e := G) (Y := f) hGm
      hf.stronglyMeasurable).measurable

end Quenched

end MeasureTheory

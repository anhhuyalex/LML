/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.RatioBound
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.L1SectionIntegral
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RelativePerturbation
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaGibbsRatio
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureStateTheorem

/-!
# The diluted SK model: near-independence of the spins seen by one new site (Proposition 6.2.7)

Talagrand's Proposition 6.2.7 is the form of Property `C` used by the cavity method. Let `ι` be
the `N - 1` sites of the cavity system (`⟨·⟩₋`, the Gibbs measure
`G = (Measure.pi fun _ => η).tilted (dilutedEnergy p θ r t)` of the disorder `(r, t)`), and let the
new site `N` carry the spin `x ∈ X` with the a priori law `η` (`Av σ_N = ∫ · dη`). The clauses
through `N` involve the disjoint sets `J j ⊆ ι` of `p - 1` further sites (the book's
`I_j \ {N}`), with `W_j (ρ, x)` depending on `ρ` only through `ρ|_{J j}`, and `ℰ = exp ∑_j W_j`.
Put `f ρ = ∫ exp (∑_j W_j (ρ, x)) dη(x)` (`Av ℰ`) and `f' ρ = ∫ s x * exp (∑_j W_j (ρ, x)) dη(x)`
(`Av σ_N ℰ` for `s = id`). The product measure `μ` of (6.42) is realized, as in the book, by
`N - 1` independent replicas:
`⟨f⟩_• = ⟨f (σ₁¹, …, σ_{N-1}^{N-1})⟩₋ = ∫ f (fun j => τ j j) ∂(pi G)`, where `τ j` is the
configuration of replica `j`. The estimate (6.43) then reads
`E₋ |⟨f'⟩₋ / ⟨f⟩₋ - ⟨f'⟩_• / ⟨f⟩_•| ≤ 8 r (p - 1)² K₀ / (N - 1) ∑_j exp (2 S_j)`.

The proof is the book's: change the spins one at a time (the chain `⟨f_{i-1}⟩ → ⟨f_i⟩` of (6.44)),
and bound each step by Property `C` (applied twice, (6.45)). Here the chain is written with the
unnormalized replica integrals of Property `C`
(`DilutedPropertyC.integral_abs_replica_ratio_sub_le`), the telescoping over the sites is
`Finset.sum_filter_lt_sub_filter_le`, and the two ends are identified with `⟨f'⟩₋ / ⟨f⟩₋` and
`⟨f'⟩_• / ⟨f⟩_•` through the replica Gibbs ratio of
`ForMathlib/Probability/Gibbs/ReplicaGibbsRatio.lean`.

## Main declarations

* `SpinGlasses.integral_pi_tilted_dilutedEnergy_div_eq`: a Gibbs replica ratio of the diluted model
  as a ratio of the unnormalized integrals of Property `C`.
* `SpinGlasses.DilutedPropertyC.integral_abs_replica_ratio_sub_le`: one step of the chain.
* `SpinGlasses.DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le`: the whole chain, for
  abstract `f`, `f'` and abstract step bounds `Q i`.
* `SpinGlasses.DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le_of_exp_sum`: Proposition 6.2.7
  for `f`, `f'` the cavity averages of `exp ∑_j W_j`, with the constants `B`, `B*` of `C` and the
  sharper bound `2 (k B + B*) / N ∑_j |J j| (e^{2 S_j} - 1)`, `k = ∑_j |J j|`.
* `SpinGlasses.DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le_of_card_eq`: the printed
  form (6.43) with `B = B* = K₀` and `|J j| = p - 1`.
* `SpinGlasses.exists_integral_abs_gibbs_ratio_sub_diag_le`: (6.43) under (6.10), with the `K₀` of
  Theorem 6.2.2; `SpinGlasses.exists_integral_abs_gibbs_ratio_sub_diag_le_units`: for Ising spins.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.2, (6.42)-(6.46),
  Proposition 6.2.7.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u v w w₁ w₂ w₃

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

omit [MeasurableSpace T] in
/-- **The Gibbs replica ratio of the diluted model for a vector observable, in site-major layout.**
For a fixed disorder `(r, t)` of bounded random functions, `(∫ Yd)⁻¹ • ∫ Yn` for the `κ`-replica
average against the product of the Gibbs measures `(Measure.pi fun _ => η).tilted (dilutedEnergy p θ
r t)` is the same ratio of the unnormalized replica integrals of Property `C`. `Yn` is valued in a
real normed space and `Yd` is real. -/
theorem inv_smul_integral_pi_tilted_dilutedEnergy_eq {E : Type w} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype κ] (p : ℕ) {θ : T → (Fin p → X) → ℝ} (hθm : ∀ t, Measurable (θ t))
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (Yn : (κ → ι → X) → E) (Yd : (κ → ι → X) → ℝ) :
    (∫ τ, Yd τ ∂Measure.pi fun _ : κ =>
        (Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t))⁻¹ •
      (∫ τ, Yn τ ∂Measure.pi fun _ : κ =>
        (Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t)) =
    (∫ σ : ι → κ → X, exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) *
        Yd (fun l j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η)⁻¹ •
      ∫ σ : ι → κ → X, exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) •
        Yn (fun l j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η := by
  have hEm := measurable_dilutedEnergy p hθm r t
  have hEbd : ∀ ρ : ι → X, dilutedEnergy p θ r t ρ ≤ ∑ I, ∑ k ∈ range (r I), Sθ (t I k) :=
    fun ρ => le_of_abs_le (abs_dilutedEnergy_le p θ r t hθ univ ρ)
  exact inv_smul_integral_pi_tilted_eq_inv_smul_integral_pi_pi _
    (integral_exp_pos_of_ae_le hEm.aemeasurable (ae_of_all _ hEbd)
      (μ := Measure.pi fun _ : ι => η)).ne' Yn Yd

omit [MeasurableSpace T] in
/-- **The Gibbs replica ratio of the diluted model in site-major layout.** For a fixed disorder
`(r, t)` of bounded random functions, the ratio of the averages of `Yn` and `Yd` over the `κ`
replicas of the Gibbs measure `(Measure.pi fun _ => η).tilted (dilutedEnergy p θ r t)` is the ratio
of the unnormalized replica integrals of Property `C`. No measurability of `Yn`, `Yd` is needed. -/
theorem integral_pi_tilted_dilutedEnergy_div_eq {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype κ] (p : ℕ) {θ : T → (Fin p → X) → ℝ} (hθm : ∀ t, Measurable (θ t))
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (Yn Yd : (κ → ι → X) → ℝ) :
    (∫ τ, Yn τ ∂Measure.pi fun _ : κ =>
        (Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t)) /
      (∫ τ, Yd τ ∂Measure.pi fun _ : κ =>
        (Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t)) =
    (∫ σ : ι → κ → X, Yn (fun l j => σ j l) *
        exp (∑ l, dilutedEnergy p θ r t fun j => σ j l)
        ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) /
      (∫ σ : ι → κ → X, Yd (fun l j => σ j l) *
        exp (∑ l, dilutedEnergy p θ r t fun j => σ j l)
        ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) := by
  simpa only [smul_eq_mul, mul_comm (exp _), inv_mul_eq_div] using
    inv_smul_integral_pi_tilted_dilutedEnergy_eq p hθm hθ η r t Yn Yd

/-- **One step of the chain (6.45), for `f'` valued in a real normed space `E`** (`E = ℝ` in the
book). Let `f ≥ 0` and `f'` with `‖f'‖ ≤ f` depend on the sites of `K`, and let `S ⊆ K` not contain
`i ∈ K`. Let `rat S` be the ratio of unnormalized replica integrals of Property `C` for the
configuration `σ ↦ (j ↦ if j ∈ S then σ j j else σ j a₀)` (the sites of `S` read their own replica
`j`, the others the base replica `a₀`). If changing the spin at `i` changes `f` and `f'` by at most
`Q f` (`hstep`), then `E ‖rat S - rat (S ∪ {i})‖ ≤ 2 (|K| B + B*) Q / N`.
The proof is the book's: `‖c⁻¹ v - a⁻¹ u‖ ≤ ‖a⁻¹ (u - v)‖ + |(a - c) / a|` for `‖v‖ ≤ c`
(`norm_inv_smul_sub_inv_smul_le`), and Property `C` for the two sign-changing functions
`f' ∘ g_S - f' ∘ g_{S ∪ {i}}` (valued in `E`) and `f ∘ g_S - f ∘ g_{S ∪ {i}}` (real: Property `C`
is assumed for `E` and for `ℝ`, with the same constants) (swapping the replicas `a₀` and `i` at the
site `i` exchanges `g_S` and `g_{S ∪ {i}}`). -/
theorem DilutedBanachPropertyC.integral_norm_replica_ratio_sub_le {E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X} [IsProbabilityMeasure η] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedBanachPropertyC.{u, u, w} E p θ ν η N γ₀ B B')
    (hr : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {K S : Finset ι} (hSK : S ⊆ K) {i : ι}
    (hi : i ∈ K) (hiS : i ∉ S) (a₀ : ι) {f : (ι → X) → ℝ} {f' : (ι → X) → E}
    (hfm : Measurable f) (hf'm : StronglyMeasurable f') {M : ℝ} (hfb : ∀ ρ, f ρ ≤ M)
    (hf0 : ∀ ρ, 0 ≤ f ρ) (hf' : ∀ ρ, ‖f' ρ‖ ≤ f ρ)
    (hfK : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f ρ = f ρ')
    (hf'K : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f' ρ = f' ρ') {Q : ℝ} (hQ : 0 ≤ Q)
    (hstep : ∀ ρ ρ', (∀ j, j ≠ i → ρ j = ρ' j) →
      ‖f' ρ - f' ρ'‖ ≤ Q * f ρ ∧ |f ρ - f ρ'| ≤ Q * f ρ) :
    ∫ ω, ‖(∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
            f (fun j => if j ∈ S then σ j j else σ j a₀)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η)⁻¹ •
          (∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
            f' (fun j => if j ∈ S then σ j j else σ j a₀)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) -
        (∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
            f (fun j => if j ∈ insert i S then σ j j else σ j a₀)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η)⁻¹ •
          (∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) •
            f' (fun j => if j ∈ insert i S then σ j j else σ j a₀)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η)‖
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * (K.card * B + B') * Q / N := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp (measurable_const.prodMk measurable_id)
  let gs : Finset ι → (ι → ι → X) → ι → X := fun S σ j => if j ∈ S then σ j j else σ j a₀
  have hgsm : ∀ S, Measurable (gs S) := fun S => measurable_pi_iff.2 fun j => by
    by_cases hj : j ∈ S
    · simp only [gs, hj, ite_true]
      fun_prop
    · simp only [gs, hj, ite_false]
      fun_prop
  have hT1 : ∀ σ : ι → ι → X,
      gs S (Function.update σ i (σ i ∘ Equiv.swap a₀ i)) = gs (insert i S) σ := fun σ => by
    funext j
    by_cases hji : j = i
    · subst hji
      simp [gs, hiS]
    · simp [gs, hji]
  have hT2 : ∀ σ : ι → ι → X,
      gs (insert i S) (Function.update σ i (σ i ∘ Equiv.swap a₀ i)) = gs S σ := fun σ => by
    funext j
    by_cases hji : j = i
    · subst hji
      simp [gs, hiS]
    · simp [gs, hji]
  have hgs_eq : ∀ σ : ι → ι → X, ∀ j, j ≠ i → gs S σ j = gs (insert i S) σ j := fun σ j hj => by
    simp [gs, hj]
  have hgsK : ∀ S', S' ⊆ K → ∀ σ σ' : ι → ι → X, (∀ j ∈ K, σ j = σ' j) →
      ∀ j ∈ K, gs S' σ j = gs S' σ' j := fun S' _ σ σ' h j hj => by
    simp only [gs, h j hj]
  have hMf : ∀ ρ, |f ρ| ≤ M := fun ρ => by rw [abs_of_nonneg (hf0 ρ)]; exact hfb ρ
  have hMf' : ∀ ρ, ‖f' ρ‖ ≤ M := fun ρ => (hf' ρ).trans (hfb ρ)
  let μ : Measure (ι → ι → X) := Measure.pi fun _ : ι => Measure.pi fun _ : ι => η
  let eb : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → (ι → ι → X) → ℝ := fun ω σ =>
    exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l)
  let NumR : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ((ι → ι → X) → ℝ) → ℝ :=
    fun ω F => ∫ σ, eb ω σ • F σ ∂μ
  let NumE : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ((ι → ι → X) → E) → E :=
    fun ω F => ∫ σ, eb ω σ • F σ ∂μ
  have hintR : ∀ (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (F : (ι → ι → X) → ℝ),
      Measurable F → (∀ σ, |F σ| ≤ M) → Integrable (fun σ => eb ω σ • F σ) μ :=
    fun ω F hF hb => integrable_smul_exp_sum_dilutedEnergy p hθm' hθ _ _ (g := fun _ => 1)
      (c := M) (y := id) (integrable_const 1) hF.aestronglyMeasurable measurable_id
      fun σ => by simpa using hb σ
  have hintE : ∀ (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (F : (ι → ι → X) → E),
      StronglyMeasurable F → (∀ σ, ‖F σ‖ ≤ M) → Integrable (fun σ => eb ω σ • F σ) μ :=
    fun ω F hF hb => integrable_smul_exp_sum_dilutedEnergy p hθm' hθ _ _ (g := fun _ => 1)
      (c := M) (y := id) (integrable_const 1) hF.aestronglyMeasurable measurable_id
      fun σ => by simpa using hb σ
  have key : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      ‖(NumR ω fun σ => f (gs S σ))⁻¹ • NumE ω (fun σ => f' (gs S σ)) -
        (NumR ω fun σ => f (gs (insert i S) σ))⁻¹ • NumE ω (fun σ => f' (gs (insert i S) σ))‖ ≤
      ‖(NumR ω fun σ => f (gs S σ))⁻¹ •
        NumE ω (fun σ => f' (gs S σ) - f' (gs (insert i S) σ))‖ +
      ‖(NumR ω fun σ => f (gs S σ))⁻¹ •
        NumR ω (fun σ => f (gs S σ) - f (gs (insert i S) σ))‖ := by
    intro ω
    have hiF : ∀ S' : Finset ι, Integrable (fun σ => eb ω σ • f (gs S' σ)) μ := fun S' =>
      hintR ω _ (hfm.comp (hgsm S')) fun σ => hMf _
    have hiF' : ∀ S' : Finset ι, Integrable (fun σ => eb ω σ • f' (gs S' σ)) μ := fun S' =>
      hintE ω _ (hf'm.comp_measurable (hgsm S')) fun σ => hMf' _
    have hb : 0 ≤ NumR ω (fun σ => f (gs S σ)) :=
      integral_nonneg fun σ => smul_nonneg (exp_pos _).le (hf0 _)
    have hcd : ‖NumE ω (fun σ => f' (gs (insert i S) σ))‖ ≤
        NumR ω (fun σ => f (gs (insert i S) σ)) :=
      norm_integral_le_of_norm_le (hiF (insert i S)) (ae_of_all _ fun σ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hf' _) (exp_pos _).le)
    have hdb : NumR ω (fun σ => f (gs (insert i S) σ)) ≤
        (1 + Q) * NumR ω (fun σ => f (gs S σ)) := by
      change ∫ σ, eb ω σ • f (gs (insert i S) σ) ∂μ ≤ (1 + Q) * ∫ σ, eb ω σ • f (gs S σ) ∂μ
      rw [← integral_const_mul]
      refine integral_mono (hiF _) ((hiF S).const_mul _) fun σ => ?_
      have := (hstep _ _ (hgs_eq σ)).2
      rw [abs_le] at this
      simp only [smul_eq_mul]
      nlinarith [exp_pos (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
        fun j => σ j l)]
    have h0 : NumR ω (fun σ => f (gs S σ)) = 0 →
        NumR ω (fun σ => f (gs (insert i S) σ)) = 0 :=
      fun h0 => le_antisymm (by simpa [h0] using hdb)
        (integral_nonneg fun σ => smul_nonneg (exp_pos _).le (hf0 _))
    have hA : NumE ω (fun σ => f' (gs S σ) - f' (gs (insert i S) σ)) =
        NumE ω (fun σ => f' (gs S σ)) - NumE ω (fun σ => f' (gs (insert i S) σ)) := by
      change ∫ σ, eb ω σ • (f' (gs S σ) - f' (gs (insert i S) σ)) ∂μ = _
      simp_rw [smul_sub]
      exact integral_sub (hiF' _) (hiF' _)
    have hB : NumR ω (fun σ => f (gs S σ) - f (gs (insert i S) σ)) =
        NumR ω (fun σ => f (gs S σ)) - NumR ω (fun σ => f (gs (insert i S) σ)) := by
      change ∫ σ, eb ω σ • (f (gs S σ) - f (gs (insert i S) σ)) ∂μ = _
      simp_rw [smul_sub]
      exact integral_sub (hiF _) (hiF _)
    have hmain := norm_inv_smul_sub_inv_smul_le (u := NumE ω (fun σ => f' (gs S σ)))
      (v := NumE ω (fun σ => f' (gs (insert i S) σ))) hb hcd h0
    rw [norm_sub_rev, hA, hB]
    refine hmain.trans_eq ?_
    rw [smul_eq_mul, Real.norm_eq_abs, div_eq_inv_mul]
  have hSKi : insert i S ⊆ K := insert_subset hi hSK
  have hfK' : ∀ S', S' ⊆ K → ∀ σ σ' : ι → ι → X, (∀ j ∈ K, σ j = σ' j) →
      f (gs S' σ) = f (gs S' σ') := fun S' hS' σ σ' hσ => hfK _ _ (hgsK S' hS' σ σ' hσ)
  have hf'K' : ∀ S', S' ⊆ K → ∀ σ σ' : ι → ι → X, (∀ j ∈ K, σ j = σ' j) →
      f' (gs S' σ) = f' (gs S' σ') := fun S' hS' σ σ' hσ => hf'K _ _ (hgsK S' hS' σ σ' hσ)
  have hfmS : ∀ S', Measurable fun σ => f (gs S' σ) := fun S' => hfm.comp (hgsm S')
  have hf'mS : ∀ S', StronglyMeasurable fun σ => f' (gs S' σ) := fun S' =>
    hf'm.comp_measurable (hgsm S')
  have hr' := dilutedPropertyC_iff_dilutedBanachPropertyC_real.1 hr
  have hC1 := h ι hN ι lam hlam K i a₀ i (f := fun σ => f (gs S σ))
    (f' := fun σ => f' (gs S σ) - f' (gs (insert i S) σ)) hQ (hfmS S) ⟨M, fun σ => hfb _⟩
    (fun σ => hf0 _) ((hf'mS S).sub (hf'mS _)) (hfK' S hSK)
    (fun σ σ' hσ => by simp only [hf'K' S hSK σ σ' hσ, hf'K' _ hSKi σ σ' hσ])
    (fun σ => by
      change f' (gs S (Function.update σ i (σ i ∘ Equiv.swap a₀ i))) -
        f' (gs (insert i S) (Function.update σ i (σ i ∘ Equiv.swap a₀ i))) =
          -(f' (gs S σ) - f' (gs (insert i S) σ))
      rw [hT1, hT2, neg_sub])
    (fun σ => (hstep _ _ (hgs_eq σ)).1)
  have hC2 := hr' ι hN ι lam hlam K i a₀ i (f := fun σ => f (gs S σ))
    (f' := fun σ => f (gs S σ) - f (gs (insert i S) σ)) hQ (hfmS S) ⟨M, fun σ => hfb _⟩
    (fun σ => hf0 _) ((hfmS S).sub (hfmS _)).stronglyMeasurable (hfK' S hSK)
    (fun σ σ' hσ => by simp only [hfK' S hSK σ σ' hσ, hfK' _ hSKi σ σ' hσ])
    (fun σ => by
      change f (gs S (Function.update σ i (σ i ∘ Equiv.swap a₀ i))) -
        f (gs (insert i S) (Function.update σ i (σ i ∘ Equiv.swap a₀ i))) =
          -(f (gs S σ) - f (gs (insert i S) σ))
      rw [hT1, hT2, neg_sub])
    (fun σ => by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hstep _ _ (hgs_eq σ)).2)
  have hI1 := integrable_norm_gibbs_ratio p hθm
    (Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) μ hQ (hfmS S)
    ((hf'mS S).sub (hf'mS _)) fun σ => (hstep _ _ (hgs_eq σ)).1
  have hI2 := integrable_norm_gibbs_ratio p hθm
    (Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) μ hQ (hfmS S)
    ((hfmS S).sub (hfmS _)).stronglyMeasurable
    fun σ => by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hstep _ _ (hgs_eq σ)).2
  calc _ ≤ ∫ ω, (‖(NumR ω fun σ => f (gs S σ))⁻¹ •
        NumE ω (fun σ => f' (gs S σ) - f' (gs (insert i S) σ))‖ +
        ‖(NumR ω fun σ => f (gs S σ))⁻¹ •
        NumR ω (fun σ => f (gs S σ) - f (gs (insert i S) σ))‖)
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hI1.add hI2)
          (ae_of_all _ fun ω => key ω)
    _ = _ + _ := integral_add hI1 hI2
    _ ≤ _ := add_le_add hC1 hC2
    _ = _ := by ring

/-- **One step of the chain (6.45).** The case `E = ℝ` of
`DilutedBanachPropertyC.integral_norm_replica_ratio_sub_le`. -/
theorem DilutedPropertyC.integral_abs_replica_ratio_sub_le {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X} [IsProbabilityMeasure η] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {K S : Finset ι} (hSK : S ⊆ K) {i : ι}
    (hi : i ∈ K) (hiS : i ∉ S) (a₀ : ι) {f f' : (ι → X) → ℝ} (hfm : Measurable f)
    (hf'm : Measurable f') {M : ℝ} (hfb : ∀ ρ, f ρ ≤ M) (hf0 : ∀ ρ, 0 ≤ f ρ)
    (hf' : ∀ ρ, |f' ρ| ≤ f ρ) (hfK : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f ρ = f ρ')
    (hf'K : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f' ρ = f' ρ') {Q : ℝ} (hQ : 0 ≤ Q)
    (hstep : ∀ ρ ρ', (∀ j, j ≠ i → ρ j = ρ' j) →
      |f' ρ - f' ρ'| ≤ Q * f ρ ∧ |f ρ - f ρ'| ≤ Q * f ρ) :
    ∫ ω, |(∫ σ : ι → ι → X, f' (fun j => if j ∈ S then σ j j else σ j a₀) *
            exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) /
          (∫ σ : ι → ι → X, f (fun j => if j ∈ S then σ j j else σ j a₀) *
            exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) -
        (∫ σ : ι → ι → X, f' (fun j => if j ∈ insert i S then σ j j else σ j a₀) *
            exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) /
          (∫ σ : ι → ι → X, f (fun j => if j ∈ insert i S then σ j j else σ j a₀) *
            exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l)
            ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η)|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * (K.card * B + B') * Q / N := by
  have hb := dilutedPropertyC_iff_dilutedBanachPropertyC_real.1 h
  simpa only [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div, mul_comm (exp _)] using
    hb.integral_norm_replica_ratio_sub_le h hθm hθ hN lam hlam hSK hi hiS a₀ hfm
      hf'm.stronglyMeasurable hfb hf0 hf' hfK hf'K hQ hstep

/-- **The chain (6.44) of Proposition 6.2.7 for `f'` valued in a real normed space.** Let `ι` be a
nonempty finite linearly ordered site type of cardinality `N` for which Property `C` holds for `E`
and for `ℝ` (same constants), let `f ≥ 0` and `f'` with `‖f'‖ ≤ f` be functions of the configuration
that depend only on the sites of `K`, and suppose that changing the spin at a site `i ∈ K` changes
`f` and `f'` by at most `Q i * f`. Then the norm `‖⟨f⟩₋⁻¹ ⟨f'⟩₋ - ⟨f⟩_•⁻¹ ⟨f'⟩_•‖` is integrable in
the disorder and has expectation at most `∑_{i ∈ K} 2 (|K| B + B*) Q i / N`, where `⟨·⟩₋` is the
one-replica Gibbs average and `⟨g⟩_• = ⟨g (σ₁¹, …, σ_N^N)⟩₋` the average of (6.42) over `N`
independent replicas. -/
theorem DilutedBanachPropertyC.integral_norm_gibbs_ratio_sub_diag_le {E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X} [IsProbabilityMeasure η] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedBanachPropertyC.{u, u, w} E p θ ν η N γ₀ B B')
    (hr : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {K : Finset ι} {f : (ι → X) → ℝ}
    {f' : (ι → X) → E} (hfm : Measurable f) (hf'm : StronglyMeasurable f') {M : ℝ}
    (hfb : ∀ ρ, f ρ ≤ M) (hf0 : ∀ ρ, 0 ≤ f ρ) (hf' : ∀ ρ, ‖f' ρ‖ ≤ f ρ)
    (hfK : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f ρ = f ρ')
    (hf'K : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f' ρ = f' ρ') {Q : ι → ℝ} (hQ : ∀ i ∈ K, 0 ≤ Q i)
    (hstep : ∀ i ∈ K, ∀ ρ ρ', (∀ j, j ≠ i → ρ j = ρ' j) →
      ‖f' ρ - f' ρ'‖ ≤ Q i * f ρ ∧ |f ρ - f ρ'| ≤ Q i * f ρ) :
    Integrable (fun ω => ‖(∫ ρ, f ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ ρ, f' ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, f (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ τ : ι → ι → X, f' (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))‖)
      (Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) ∧
    ∫ ω, ‖(∫ ρ, f ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ ρ, f' ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, f (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ τ : ι → ι → X, f' (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))‖
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      ∑ i ∈ K, 2 * (K.card * B + B') * Q i / N := by
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp (measurable_const.prodMk measurable_id)
  let gs : Finset ι → (ι → ι → X) → ι → X := fun S σ j => if j ∈ S then σ j j else σ j a₀
  have hgsm : ∀ S, Measurable (gs S) := fun S => measurable_pi_iff.2 fun j => by
    by_cases hj : j ∈ S
    · simp only [gs, hj, ite_true]
      fun_prop
    · simp only [gs, hj, ite_false]
      fun_prop
  let μ : Measure (ι → ι → X) := Measure.pi fun _ : ι => Measure.pi fun _ : ι => η
  let rat : Finset ι → ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → E := fun S ω =>
    (∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
        fun j => σ j l) • f (gs S σ) ∂μ)⁻¹ •
      ∫ σ : ι → ι → X, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
        fun j => σ j l) • f' (gs S σ) ∂μ
  have hgs0 : ∀ σ : ι → ι → X, gs ∅ σ = fun j => σ j a₀ := fun σ => by
    funext j; simp [gs]
  have hgsK : ∀ σ : ι → ι → X, ∀ j ∈ K, gs K σ j = σ j j := fun σ j hj => by simp [gs, hj]
  have hsingle : ∀ ω, (∫ ρ, f ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ ρ, f' ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) = rat ∅ ω := fun ω => by
    have hEm := measurable_dilutedEnergy p hθm' (fun I => (ω I).1) (fun I => (ω I).2)
    have hEbd : ∀ ρ : ι → X, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) ρ ≤
        ∑ I, ∑ k ∈ range (ω I).1, Sθ ((ω I).2 k) := fun ρ =>
      le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ ρ)
    have := isProbabilityMeasure_tilted_of_ae_le hEm.aemeasurable (ae_of_all _ hEbd)
      (μ := Measure.pi fun _ : ι => η)
    rw [← integral_pi_eval ((Measure.pi fun _ : ι => η).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) a₀ f' hf'm.aestronglyMeasurable,
      ← integral_pi_eval ((Measure.pi fun _ : ι => η).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) a₀ f hfm.aestronglyMeasurable,
      inv_smul_integral_pi_tilted_dilutedEnergy_eq p hθm' hθ η _ _ (fun τ => f' (τ a₀))
        (fun τ => f (τ a₀))]
    simp only [rat, hgs0, smul_eq_mul, μ]
  have hdiag : ∀ ω, (∫ τ : ι → ι → X, f (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))⁻¹ •
          (∫ τ : ι → ι → X, f' (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) = rat K ω := fun ω => by
    rw [inv_smul_integral_pi_tilted_dilutedEnergy_eq p hθm' hθ η _ _ (fun τ => f' (fun j => τ j j))
      (fun τ => f (fun j => τ j j))]
    have e1 : ∀ σ : ι → ι → X, f' (gs K σ) = f' (fun j => σ j j) := fun σ =>
      hf'K _ _ (hgsK σ)
    have e2 : ∀ σ : ι → ι → X, f (gs K σ) = f (fun j => σ j j) := fun σ => hfK _ _ (hgsK σ)
    simp only [rat, e1, e2, smul_eq_mul, μ]
  have hrat_meas : ∀ S, StronglyMeasurable (rat S) := fun S =>
    ((stronglyMeasurable_integral_smul_exp_dilutedEnergy p hθm
      (hfm.comp (hgsm S)).stronglyMeasurable μ).measurable.inv.stronglyMeasurable).smul
      (stronglyMeasurable_integral_smul_exp_dilutedEnergy p hθm (hf'm.comp_measurable (hgsm S)) μ)
  have hrat_le : ∀ S ω, ‖rat S ω‖ ≤ 1 := fun S ω =>
    norm_gibbs_ratio_le p θ μ _ _ zero_le_one (fun σ => by simpa using hf' (gs S σ))
  let Sl : ι → Finset ι := fun i => {x ∈ K | x < i}
  have hins : ∀ j ∈ K, {x ∈ K | x ≤ j} = insert j (Sl j) := fun j hj => by
    ext x
    simp only [Sl, mem_filter, mem_insert]
    constructor
    · rintro ⟨hx, hxj⟩
      exact hxj.eq_or_lt.imp id fun h => ⟨hx, h⟩
    · rintro (rfl | ⟨hx, hxj⟩)
      exacts [⟨hj, le_rfl⟩, ⟨hx, hxj.le⟩]
  have hA : ∀ i ∈ K, ∫ ω, ‖rat (Sl i) ω - rat (insert i (Sl i)) ω‖
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * (K.card * B + B') * Q i / N := fun i hi =>
    h.integral_norm_replica_ratio_sub_le hr hθm hθ hN lam hlam (filter_subset _ _ : Sl i ⊆ K) hi
      (by simp) a₀ hfm hf'm hfb hf0 hf' hfK hf'K (hQ i hi) (hstep i hi)
  have hD : ∀ i ∈ K, Integrable (fun ω => ‖rat (Sl i) ω - rat (insert i (Sl i)) ω‖)
      (Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) := fun i _ =>
    Integrable.of_bound (C := 2)
      ((hrat_meas _).sub (hrat_meas _)).norm.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [norm_norm]
        have h1 := hrat_le (Sl i) ω
        have h2 := hrat_le (insert i (Sl i)) ω
        exact (norm_sub_le _ _).trans (by linarith))
  simp only [hsingle, hdiag]
  refine ⟨Integrable.of_bound (C := 2) ((hrat_meas _).sub (hrat_meas _)).norm.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_), ?_⟩
  · rw [norm_norm]
    exact (norm_sub_le _ _).trans (by linarith [hrat_le ∅ ω, hrat_le K ω])
  calc _ ≤ ∫ ω, ∑ i ∈ K, ‖rat (Sl i) ω - rat (insert i (Sl i)) ω‖
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (integrable_finsetSum _ hD) (ae_of_all _ fun ω => by
            have tele := Finset.sum_filter_lt_sub_filter_le (fun S => rat S ω) K
            rw [Finset.sum_congr rfl fun j hj => by rw [hins j hj]] at tele
            change ‖rat ∅ ω - rat K ω‖ ≤ _
            rw [← tele]
            exact norm_sum_le _ _)
    _ = ∑ i ∈ K, ∫ ω, ‖rat (Sl i) ω - rat (insert i (Sl i)) ω‖
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) :=
        integral_finsetSum _ hD
    _ ≤ _ := sum_le_sum hA

/-- **The chain (6.44) of Proposition 6.2.7 for abstract `f`, `f'`.** Let `ι` be a nonempty finite
linearly ordered site type of cardinality `N` for which Property `C` holds, let `f ≥ 0` and `f'`
with `|f'| ≤ f` be functions of the configuration that depend only on the sites of `K`, and
suppose that changing the spin at a site `i ∈ K` changes `f` and `f'` by at most `Q i * f`. Then
`E |⟨f'⟩₋ / ⟨f⟩₋ - ⟨f'⟩_• / ⟨f⟩_•| ≤ ∑_{i ∈ K} 2 (|K| B + B*) Q i / N`,
where `⟨·⟩₋` is the one-replica Gibbs average and `⟨g⟩_• = ⟨g (σ₁¹, …, σ_N^N)⟩₋` the average of
(6.42) over `N` independent replicas of the Gibbs measure. -/
theorem DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X} [IsProbabilityMeasure η] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {K : Finset ι} {f f' : (ι → X) → ℝ}
    (hfm : Measurable f) (hf'm : Measurable f') {M : ℝ} (hfb : ∀ ρ, f ρ ≤ M)
    (hf0 : ∀ ρ, 0 ≤ f ρ) (hf' : ∀ ρ, |f' ρ| ≤ f ρ)
    (hfK : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f ρ = f ρ')
    (hf'K : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f' ρ = f' ρ') {Q : ι → ℝ} (hQ : ∀ i ∈ K, 0 ≤ Q i)
    (hstep : ∀ i ∈ K, ∀ ρ ρ', (∀ j, j ≠ i → ρ j = ρ' j) →
      |f' ρ - f' ρ'| ≤ Q i * f ρ ∧ |f ρ - f ρ'| ≤ Q i * f ρ) :
    ∫ ω, |(∫ ρ, f' ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ ρ, f ρ ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, f' (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, f (fun j => τ j j) ∂Measure.pi fun _ : ι =>
            (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      ∑ i ∈ K, 2 * (K.card * B + B') * Q i / N := by
  have hb := dilutedPropertyC_iff_dilutedBanachPropertyC_real.1 h
  have := (hb.integral_norm_gibbs_ratio_sub_diag_le h hθm hθ hN lam hlam hfm
    hf'm.stronglyMeasurable hfb hf0 (fun ρ => by simpa using hf' ρ) hfK hf'K hQ
    (fun i hi ρ ρ' hρ => by simpa only [Real.norm_eq_abs] using hstep i hi ρ ρ' hρ)).2
  simpa only [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div] using this

omit [MeasurableSpace X] [MeasurableSpace T] in
/-- **A relative perturbation of the weight `exp ∑_j W j`.** If the sets `J j` are pairwise
disjoint, `W j` depends on `ρ` only through `ρ|_{J j}` and `|W j| ≤ S j`, changing the spin of `ρ`
at a site `i ∈ J j₀` multiplies `exp ∑_j W j ρ x` by at most `exp (2 S j₀)`: the change is at most
`(e^{2 S j₀} - 1) exp ∑_j W j ρ x`. -/
theorem abs_exp_sum_sub_exp_sum_le {Y R ι : Type*} [Fintype R] {J : R → Finset ι}
    (hJ : Pairwise (Function.onFun Disjoint J)) {W : R → (ι → X) → Y → ℝ}
    (hWJ : ∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) {S : R → ℝ}
    (hWS : ∀ j ρ x, |W j ρ x| ≤ S j) (j₀ : R) {i : ι} (hi : i ∈ J j₀) (ρ ρ' : ι → X)
    (hρ : ∀ k, k ≠ i → ρ k = ρ' k) (x : Y) :
    |exp (∑ j, W j ρ x) - exp (∑ j, W j ρ' x)| ≤
      (exp (2 * S j₀) - 1) * exp (∑ j, W j ρ x) := by
  have hdiff : ∑ j, W j ρ' x - ∑ j, W j ρ x = W j₀ ρ' x - W j₀ ρ x := by
    rw [← sum_sub_distrib, sum_eq_single j₀ (fun u _ hu => ?_) (fun h => absurd (mem_univ _) h)]
    rw [hWJ u ρ' ρ x fun k hk => (hρ k fun hki => ?_).symm, sub_self]
    subst hki
    exact Finset.disjoint_left.1 (hJ hu) hk hi
  rw [abs_sub_comm]
  refine abs_exp_sub_exp_le_mul_exp_of_abs_sub_le (c := 2 * S j₀) ?_
  rw [hdiff]
  calc |W j₀ ρ' x - W j₀ ρ x| ≤ |W j₀ ρ' x| + |W j₀ ρ x| := abs_sub _ _
    _ ≤ 2 * S j₀ := by linarith [hWS j₀ ρ' x, hWS j₀ ρ x]

omit [MeasurableSpace X] [MeasurableSpace T] in
/-- Summing the weights `c j` of the sets `J j` containing each site of `⋃ J j` counts every `J j`
once with its cardinality. -/
theorem sum_biUnion_sum_ite_eq {R ι : Type*} [Fintype R] [DecidableEq ι] (J : R → Finset ι)
    (c : R → ℝ) :
    ∑ i ∈ Finset.univ.biUnion J, (∑ j, if i ∈ J j then c j else 0) =
      ∑ j, (J j).card * c j := by
  have hK : ∀ j, J j ⊆ Finset.univ.biUnion J := fun j =>
    subset_biUnion_of_mem J (mem_univ j)
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_mem, inter_eq_right.2 (hK j), sum_const, nsmul_eq_mul]

omit [MeasurableSpace X] [MeasurableSpace T] in
/-- A site of the block `J j₀` of a family of pairwise disjoint blocks lies in no other block. -/
theorem sum_ite_mem_eq_of_mem {R ι : Type*} [Fintype R] [DecidableEq ι] {J : R → Finset ι}
    (hJ : Pairwise (Function.onFun Disjoint J)) (c : R → ℝ) {j₀ : R} {i : ι} (hi : i ∈ J j₀) :
    (∑ j, if i ∈ J j then c j else 0) = c j₀ := by
  rw [sum_eq_single j₀ (fun u _ hu => ?_) (fun h => absurd (mem_univ _) h)]
  · simp [hi]
  · rw [ite_eq_right_iff]
    exact fun hiu => absurd hi (Finset.disjoint_left.1 (hJ hu) hiu)

/-- **Proposition 6.2.7 (6.43), with the constants `B`, `B*` of Property `C`.** The cavity
system has the sites `ι` (spins in `X`, law `η`), the new spin lives in `Y` with law `η'`, the sets
`J j ⊆ ι` are pairwise disjoint, `W j (ρ, x)` depends on `ρ` only through `ρ|_{J j}` and is
bounded by `S j`, and `s` is a measurable observable of the new spin with `|s| ≤ 1` (`s = id` on
Ising spins). With
`f ρ = Av exp ∑_j W j (ρ, ·)` and `f' ρ = Av s exp ∑_j W j (ρ, ·)`,
`E₋ |⟨f'⟩₋ / ⟨f⟩₋ - ⟨f'⟩_• / ⟨f⟩_•| ≤ 2 (k B + B*) / N ∑_j |J j| (e^{2 S_j} - 1)`, `k = ∑_j |J j|`,
where `⟨g⟩_• = ⟨g (σ₁¹, …, σ_N^N)⟩₋` is the average of (6.42). -/
theorem DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le_of_exp_sum {p : ℕ}
    {θ : T → (Fin p → X) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X}
    [IsProbabilityMeasure η] {Y : Type*} [MeasurableSpace Y] {η' : Measure Y}
    [IsProbabilityMeasure η'] {N : ℕ} {γ₀ B B' : ℝ} (h : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {R : Type v} [Fintype R] {J : R → Finset ι}
    (hJ : Pairwise (Function.onFun Disjoint J)) {W : R → (ι → X) → Y → ℝ}
    (hWm : ∀ j, Measurable (Function.uncurry (W j)))
    (hWJ : ∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) {S : R → ℝ}
    (hWS : ∀ j ρ x, |W j ρ x| ≤ S j) {s : Y → ℝ} (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) :
    ∫ ω, |(∫ ρ, (∫ x, s x * exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, (∫ x, s x * exp (∑ j, W j (fun k => τ k k) x) ∂η')
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, (∫ x, exp (∑ j, W j (fun k => τ k k) x) ∂η')
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * ((∑ j, (J j).card) * B + B') / N * ∑ j, (J j).card * (exp (2 * S j) - 1) := by
  have hWm' : ∀ j, Measurable (fun q : (ι → X) × Y => W j q.1 q.2) := hWm
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure η
  obtain ⟨x₀⟩ := hX
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure η'
  have hS0 : ∀ j, 0 ≤ S j := fun j => (abs_nonneg _).trans (hWS j (fun _ => x₀) y₀)
  -- the weight `A ρ x = exp (∑ j, W j ρ x)` and its integral against a bounded observable
  have hAm : Measurable fun q : (ι → X) × Y => exp (∑ j, W j q.1 q.2) :=
    measurable_exp.comp (Finset.measurable_sum _ fun j _ => hWm' j)
  have hAx : ∀ ρ, Measurable fun x => exp (∑ j, W j ρ x) := fun ρ =>
    hAm.comp (measurable_const.prodMk measurable_id)
  have hAb : ∀ ρ x, exp (∑ j, W j ρ x) ≤ exp (∑ j, S j) := fun ρ x =>
    exp_le_exp.2 (sum_le_sum fun j _ => (le_abs_self _).trans (hWS j ρ x))
  have hAi : ∀ ρ, Integrable (fun x => exp (∑ j, W j ρ x)) η' := fun ρ =>
    Integrable.of_bound (hAx ρ).aestronglyMeasurable (exp (∑ j, S j))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hAb ρ x)
  have hsAi : ∀ ρ, Integrable (fun x => s x * exp (∑ j, W j ρ x)) η' := fun ρ =>
    (hAi ρ).bdd_mul hs.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hs1 x)
  have hfm : Measurable fun ρ : ι → X => ∫ x, exp (∑ j, W j ρ x) ∂η' :=
    (hAm.stronglyMeasurable.integral_prod_right' (ν := η')).measurable
  have hf'm : Measurable fun ρ : ι → X => ∫ x, s x * exp (∑ j, W j ρ x) ∂η' :=
    ((hs.comp measurable_snd).mul hAm).stronglyMeasurable.integral_prod_right'
      (ν := η') |>.measurable
  have hfb : ∀ ρ : ι → X, ∫ x, exp (∑ j, W j ρ x) ∂η' ≤ exp (∑ j, S j) := fun ρ =>
    calc _ ≤ ∫ _, exp (∑ j, S j) ∂η' :=
          integral_mono (hAi ρ) (integrable_const _) (hAb ρ)
      _ = _ := by simp
  have hf0 : ∀ ρ : ι → X, 0 ≤ ∫ x, exp (∑ j, W j ρ x) ∂η' := fun ρ =>
    integral_nonneg fun x => (exp_pos _).le
  have hf' : ∀ ρ : ι → X, |∫ x, s x * exp (∑ j, W j ρ x) ∂η'| ≤ ∫ x, exp (∑ j, W j ρ x) ∂η' :=
    fun ρ => by
      have := norm_integral_le_of_norm_le (hAi ρ) (f := fun x => s x * exp (∑ j, W j ρ x))
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
          exact mul_le_of_le_one_left (exp_pos _).le (hs1 x))
      simpa only [Real.norm_eq_abs] using this
  have hK : ∀ j, J j ⊆ Finset.univ.biUnion J := fun j =>
    subset_biUnion_of_mem J (mem_univ j)
  have hfK : ∀ ρ ρ' : ι → X, (∀ k ∈ Finset.univ.biUnion J, ρ k = ρ' k) →
      ∫ x, exp (∑ j, W j ρ x) ∂η' = ∫ x, exp (∑ j, W j ρ' x) ∂η' := fun ρ ρ' hρ => by
    congr 1; funext x
    exact congrArg exp (sum_congr rfl fun j _ => hWJ j ρ ρ' x fun k hk => hρ k (hK j hk))
  have hf'K : ∀ ρ ρ' : ι → X, (∀ k ∈ Finset.univ.biUnion J, ρ k = ρ' k) →
      ∫ x, s x * exp (∑ j, W j ρ x) ∂η' = ∫ x, s x * exp (∑ j, W j ρ' x) ∂η' := fun ρ ρ' hρ => by
    congr 1; funext x
    exact congrArg (s x * ·) (congrArg exp (sum_congr rfl fun j _ =>
      hWJ j ρ ρ' x fun k hk => hρ k (hK j hk)))
  have hQ0 : ∀ i, 0 ≤ ∑ j, if i ∈ J j then exp (2 * S j) - 1 else 0 := fun i =>
    sum_nonneg fun j _ => by
      split_ifs
      · linarith [one_le_exp (by linarith [hS0 j] : 0 ≤ 2 * S j)]
      · exact le_rfl
  have key := h.integral_abs_gibbs_ratio_sub_diag_le hθm hθ hN lam hlam
    (K := Finset.univ.biUnion J) hfm hf'm hfb hf0 hf' hfK hf'K
    (Q := fun i => ∑ j, if i ∈ J j then exp (2 * S j) - 1 else 0) (fun i _ => hQ0 i)
    (fun i hi ρ ρ' hρ => by
      obtain ⟨j₀, -, hj₀⟩ := mem_biUnion.1 hi
      rw [sum_ite_mem_eq_of_mem hJ (fun j => exp (2 * S j) - 1) hj₀]
      have hq := abs_exp_sum_sub_exp_sum_le hJ hWJ hWS j₀ hj₀ ρ ρ' hρ
      exact ⟨(abs_integral_mul_sub_integral_mul_le_of_abs_sub_le hs.aestronglyMeasurable hs1
          (hAi ρ) (hAi ρ') hq), (abs_integral_sub_integral_le_of_abs_sub_le (hAi ρ) (hAi ρ') hq)⟩)
  refine key.trans (le_of_eq ?_)
  have hcard : (Finset.univ.biUnion J).card = ∑ j, (J j).card :=
    card_biUnion fun a _ b _ hab => hJ hab
  rw [← sum_div, ← mul_sum, sum_biUnion_sum_ite_eq J (fun j => exp (2 * S j) - 1), hcard]
  push_cast
  ring

/-- **The arithmetic of the product approximation.** For `r` blocks of `m` sites and `0 ≤ K₀`,
`2 (r m K₀ + K₀) / N ∑_j m (e^{2 S_j} - 1) ≤ 8 r m² K₀ / N ∑_j e^{2 S_j}`. -/
theorem two_mul_card_mul_sum_exp_sub_one_le {R : Type*} [Fintype R] (m : ℕ) {S : R → ℝ}
    (hS0 : ∀ j, 0 ≤ S j) {K₀ N : ℝ} (hK₀ : 0 ≤ K₀) (hN : 0 < N) :
    2 * ((Fintype.card R : ℝ) * m * K₀ + K₀) / N * ∑ j, (m : ℝ) * (exp (2 * S j) - 1) ≤
      8 * Fintype.card R * (m : ℝ) ^ 2 * K₀ / N * ∑ j, exp (2 * S j) := by
  set r : ℝ := (Fintype.card R : ℝ)
  set m' : ℝ := (m : ℝ)
  have hm : 0 ≤ m' := Nat.cast_nonneg _
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hT : ∀ j, 0 ≤ exp (2 * S j) - 1 := fun j => by
    linarith [one_le_exp (by linarith [hS0 j] : 0 ≤ 2 * S j)]
  rw [← mul_sum]
  set T' := ∑ j, (exp (2 * S j) - 1) with hTdef
  set U := ∑ j, exp (2 * S j)
  have hT0 : 0 ≤ T' := sum_nonneg fun j _ => hT j
  have hTU : T' ≤ U := sum_le_sum fun j _ => by linarith
  have hU0 : 0 ≤ U := hT0.trans hTU
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hN.le
  rcases Nat.eq_zero_or_pos (Fintype.card R * m) with h0 | hpos
  · rcases Nat.mul_eq_zero.1 h0 with hR | hp1
    · have hR' : IsEmpty R := Fintype.card_eq_zero_iff.1 hR
      have : T' = 0 := by simp [hTdef]
      have hr0 : r = 0 := by simp [r]
      rw [this, hr0]; simp
    · have : m' = 0 := by simp [m', hp1]
      rw [this]; simp
  · have hk : 1 ≤ r * m' := by
      have : (1 : ℝ) ≤ ((Fintype.card R * m : ℕ) : ℝ) := by exact_mod_cast hpos
      simpa [r, m'] using this
    have hA : r * m' * K₀ + K₀ ≤ 2 * (r * m' * K₀) := by nlinarith
    have h1 : 2 * (r * m' * K₀ + K₀) * (m' * T') ≤ 2 * (2 * (r * m' * K₀)) * (m' * T') :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hm hT0)
    have h2 : 2 * (2 * (r * m' * K₀)) * (m' * T') ≤ 2 * (2 * (r * m' * K₀)) * (m' * U) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTU hm) (by positivity)
    have h3 : 0 ≤ r * m' * K₀ * (m' * U) := by positivity
    nlinarith

/-- **Proposition 6.2.7** (Talagrand (6.43)). If Property `C(N, γ₀, K₀, K₀)` holds for the cavity
system of `N` sites (the book's `N - 1`), then for `r` pairwise disjoint sets `J j` of `p - 1`
sites,
`E₋ |⟨Av σ_N ℰ⟩₋ / ⟨Av ℰ⟩₋ - ⟨Av σ_N ℰ⟩_• / ⟨Av ℰ⟩_•| ≤ 8 r (p - 1)² K₀ / N ∑_j exp (2 S_j)`,
with `⟨·⟩_•` the average (6.42) over `N` replicas. The constant `8` is the book's; the proof gives
`2 (r (p - 1) + 1) (p - 1) K₀ / N ∑_j (e^{2 S_j} - 1)`. -/
theorem DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le_of_card_eq {p : ℕ}
    {θ : T → (Fin p → X) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X}
    [IsProbabilityMeasure η] {Y : Type*} [MeasurableSpace Y] {η' : Measure Y}
    [IsProbabilityMeasure η'] {N : ℕ} {γ₀ K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (h : DilutedPropertyC.{u, u} p θ ν η N γ₀ K₀ K₀)
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {R : Type v} [Fintype R] {J : R → Finset ι}
    (hJ : Pairwise (Function.onFun Disjoint J)) (hJc : ∀ j, (J j).card = p - 1)
    {W : R → (ι → X) → Y → ℝ} (hWm : ∀ j, Measurable (Function.uncurry (W j)))
    (hWJ : ∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) {S : R → ℝ}
    (hWS : ∀ j ρ x, |W j ρ x| ≤ S j) {s : Y → ℝ} (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) :
    ∫ ω, |(∫ ρ, (∫ x, s x * exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, (∫ x, s x * exp (∑ j, W j (fun k => τ k k) x) ∂η')
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, (∫ x, exp (∑ j, W j (fun k => τ k k) x) ∂η')
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      8 * Fintype.card R * (p - 1 : ℕ) ^ 2 * K₀ / N * ∑ j, exp (2 * S j) := by
  refine (h.integral_abs_gibbs_ratio_sub_diag_le_of_exp_sum hθm hθ hN lam hlam hJ hWm hWJ hWS hs
    hs1).trans ?_
  simp only [hJc, sum_const, card_univ, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < N := by
    rw [← hN]; exact_mod_cast Fintype.card_pos
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure η'
  have hS0 : ∀ j, 0 ≤ S j := fun j => (abs_nonneg _).trans (hWS j (fun _ => x₀) y₀)
  have := two_mul_card_mul_sum_exp_sub_one_le (R := R) (p - 1) hS0 hK₀ hNpos
  convert this using 3
  push_cast
  ring

/-- **Proposition 6.2.7 (6.43), unconditional.** Under the high-temperature condition (6.10)
`16 γ₀ p E S e^{4S} ≤ 1` on the random function `θ`, the estimate (6.43) holds with
`K₀ = max 1 (4 p γ₀ (p (1 + γ₀) + 1))` of Theorem 6.2.2, for every system of `N` sites with rate
`γ ≤ γ₀`. -/
theorem exists_integral_abs_gibbs_ratio_sub_diag_le (p : ℕ) (γ₀ : ℝ) :
    ∃ K₀ : ℝ, ∀ {X : Type w₁} {Y : Type w₃} {T : Type w₂} [MeasurableSpace X] [MeasurableSpace Y]
      [MeasurableSpace T]
      {θ : T → (Fin p → X) → ℝ}, Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν → ∀ (η : Measure X) [IsProbabilityMeasure η]
        (η' : Measure Y) [IsProbabilityMeasure η'],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
      ∀ {R : Type v} [Fintype R] {J : R → Finset ι}, Pairwise (Function.onFun Disjoint J) →
        (∀ j, (J j).card = p - 1) → ∀ {W : R → (ι → X) → Y → ℝ},
        (∀ j, Measurable (Function.uncurry (W j))) →
        (∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) → ∀ {S : R → ℝ},
        (∀ j ρ x, |W j ρ x| ≤ S j) → ∀ {s : Y → ℝ}, Measurable s → (∀ x, |s x| ≤ 1) →
        ∫ ω, |(∫ ρ, (∫ x, s x * exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
              (∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
            (∫ τ : ι → ι → X, (∫ x, s x * exp (∑ j, W j (fun k => τ k k) x) ∂η')
                ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
                  (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
              (∫ τ : ι → ι → X, (∫ x, exp (∑ j, W j (fun k => τ k k) x) ∂η')
                ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
                  (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          8 * Fintype.card R * (p - 1 : ℕ) ^ 2 * K₀ / Fintype.card ι * ∑ j, exp (2 * S j) :=
  ⟨max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1)),
    fun hθm _ hSm hθ ν _ hU η _ _ _ h610 _ _ _ _ lam hlam _ _ _ hJ hJc _ hWm hWJ _ hWS _ hs hs1 =>
      (dilutedPropertyC_of_sixteen_mul_le_one p hθm hSm hθ ν hU η h610
        (Fintype.card _)).integral_abs_gibbs_ratio_sub_diag_le_of_card_eq (le_max_of_le_left
          zero_le_one) hθm hθ rfl lam hlam hJ hJc hWm hWJ hWS hs hs1⟩

/-- **Proposition 6.2.7 (6.43) for Ising spins.** On `ℤˣ` with the uniform probability measure
(`Av` is the average over `σ_N = ±1`), the functions `W_j` of the book are automatically
measurable (a function on a finite set), so only the measurability of `θ` and the integrability
of `S e^{4S}` remain. The observable `s` is `σ_N ↦ σ_N`. -/
theorem exists_integral_abs_gibbs_ratio_sub_diag_le_units (p : ℕ) (γ₀ : ℝ) :
    ∃ K₀ : ℝ, ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin p → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
      ∀ {R : Type v} [Fintype R] {J : R → Finset ι}, Pairwise (Function.onFun Disjoint J) →
        (∀ j, (J j).card = p - 1) → ∀ {W : R → (ι → ℤˣ) → ℤˣ → ℝ},
        (∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) → ∀ {S : R → ℝ},
        (∀ j ρ x, |W j ρ x| ≤ S j) →
        ∫ ω, |(∫ ρ, (∫ x, ((x : ℤ) : ℝ) * exp (∑ j, W j ρ x)
                ∂uniformOn (Set.univ : Set ℤˣ)) ∂(Measure.pi fun _ : ι =>
                  uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
              (∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂uniformOn (Set.univ : Set ℤˣ))
                ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
            (∫ τ : ι → ι → ℤˣ, (∫ x, ((x : ℤ) : ℝ) * exp (∑ j, W j (fun k => τ k k) x)
                ∂uniformOn (Set.univ : Set ℤˣ))
                ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι =>
                  uniformOn (Set.univ : Set ℤˣ)).tilted
                  (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
              (∫ τ : ι → ι → ℤˣ, (∫ x, exp (∑ j, W j (fun k => τ k k) x)
                ∂uniformOn (Set.univ : Set ℤˣ))
                ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι =>
                  uniformOn (Set.univ : Set ℤˣ)).tilted
                  (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          8 * Fintype.card R * (p - 1 : ℕ) ^ 2 * K₀ / Fintype.card ι * ∑ j, exp (2 * S j) := by
  obtain ⟨K₀, hK₀⟩ := exists_integral_abs_gibbs_ratio_sub_diag_le.{u, v, 0, w₂, 0} p γ₀
  refine ⟨K₀, fun hθm _ hSm hθ ν _ hU h610 _ _ _ _ lam hlam _ _ _ hJ hJc _ hWJ _ hWS => ?_⟩
  exact hK₀ hθm hSm hθ ν hU (uniformOn (Set.univ : Set ℤˣ)) (uniformOn (Set.univ : Set ℤˣ))
    h610 lam hlam hJ hJc
    (fun j => measurable_of_countable _) hWJ hWS (measurable_of_countable _)
    (fun x => by
      rcases Int.units_eq_one_or x with rfl | rfl <;> simp)

/-- **Lemma 6.6.6** (Talagrand (6.156)), for a general spin space. The cavity system has the sites
`ι` (spins in `X`, law `η`), the removed spins live in `Y` with law `η'` (the book: `Y = ℝ^k`, `η' =
η^{⊗ k}`), the sets `J j ⊆ ι` are pairwise disjoint, `W j (ρ, x)` depends on `ρ` only through `ρ|_{J
j}` and is bounded by `S j`. Put `ℰ(ρ, x) = exp ∑_j W j (ρ, x)` and `f ρ = Av ℰ(ρ, ·)`. Then `E₋ Av
|⟨ℰ⟩₋ / ⟨Av ℰ⟩₋ - ⟨ℰ⟩_• / ⟨Av ℰ⟩_•| ≤ 2 (k B + B*) / N ∑_j |J j| (e^{2 S_j} - 1)`, `k = ∑_j |J j|`,
if Property `C` holds with constants `B, B*` for `ℝ` and for the Banach space `L¹(η')`: the
`L¹(η')`-valued observable `f' ρ = [ℰ(ρ, ·)]` has `‖f' ρ‖ = f ρ`, so it is Proposition 6.2.7 for `E
= L¹(η')`, and the `L¹` norm of the Gibbs average dominates `Av |·|`
(`integral_abs_sub_integral_le_norm_sub_integral_toL1`). The printed constant of (6.156) has an
undefined `k` (blueprint remark `rem:sg-tal:continuous-errata-6156`); `L¹(η')` must be separable. -/
theorem DilutedBanachPropertyC.integral_integral_abs_gibbs_ratio_sub_diag_le_of_exp_sum {p : ℕ}
    {θ : T → (Fin p → X) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X}
    [IsProbabilityMeasure η] {Y : Type w₁} [MeasurableSpace Y] {η' : Measure Y}
    [IsProbabilityMeasure η'] [TopologicalSpace.SeparableSpace (Lp ℝ 1 η')] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedBanachPropertyC.{u, u, w₁} (Lp ℝ 1 η') p θ ν η N γ₀ B B')
    (hr : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {R : Type v} [Fintype R] {J : R → Finset ι}
    (hJ : Pairwise (Function.onFun Disjoint J)) {W : R → (ι → X) → Y → ℝ}
    (hWm : ∀ j, Measurable (Function.uncurry (W j)))
    (hWJ : ∀ j ρ ρ' x, (∀ i ∈ J j, ρ i = ρ' i) → W j ρ x = W j ρ' x) {S : R → ℝ}
    (hWS : ∀ j ρ x, |W j ρ x| ≤ S j) :
    ∫ ω, ∫ x, |(∫ ρ, exp (∑ j, W j ρ x) ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ ρ, (∫ x, exp (∑ j, W j ρ x) ∂η') ∂(Measure.pi fun _ : ι => η).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, exp (∑ j, W j (fun k => τ k k) x)
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, (∫ x, exp (∑ j, W j (fun k => τ k k) x) ∂η')
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))| ∂η'
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * ((∑ j, (J j).card) * B + B') / N * ∑ j, (J j).card * (exp (2 * S j) - 1) := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure η
  obtain ⟨x₀⟩ := hX
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure η'
  have hS0 : ∀ j, 0 ≤ S j := fun j => (abs_nonneg _).trans (hWS j (fun _ => x₀) y₀)
  have hAm : Measurable fun q : (ι → X) × Y => exp (∑ j, W j q.1 q.2) :=
    measurable_exp.comp (Finset.measurable_sum _ fun j _ => hWm j)
  have hAx : ∀ ρ, Measurable fun x => exp (∑ j, W j ρ x) := fun ρ =>
    hAm.comp (measurable_const.prodMk measurable_id)
  have hAb : ∀ ρ x, exp (∑ j, W j ρ x) ≤ exp (∑ j, S j) := fun ρ x =>
    exp_le_exp.2 (sum_le_sum fun j _ => (le_abs_self _).trans (hWS j ρ x))
  have hAi : ∀ ρ, Integrable (fun x => exp (∑ j, W j ρ x)) η' := fun ρ =>
    Integrable.of_bound (hAx ρ).aestronglyMeasurable (exp (∑ j, S j))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hAb ρ x)
  let f : (ι → X) → ℝ := fun ρ => ∫ x, exp (∑ j, W j ρ x) ∂η'
  let f' : (ι → X) → Lp ℝ 1 η' := fun ρ => (hAi ρ).toL1 (fun x => exp (∑ j, W j ρ x))
  have hfm : Measurable f := (hAm.stronglyMeasurable.integral_prod_right' (ν := η')).measurable
  have hf'm : StronglyMeasurable f' :=
    stronglyMeasurable_toL1_section (F := fun q : (ι → X) × Y => exp (∑ j, W j q.1 q.2)) hAm hAi
  have hfb : ∀ ρ, f ρ ≤ exp (∑ j, S j) := fun ρ =>
    calc _ ≤ ∫ _, exp (∑ j, S j) ∂η' := integral_mono (hAi ρ) (integrable_const _) (hAb ρ)
      _ = _ := by simp
  have hf0 : ∀ ρ, 0 ≤ f ρ := fun ρ => integral_nonneg fun x => (exp_pos _).le
  have hnorm : ∀ ρ, ‖f' ρ‖ = f ρ := fun ρ => by
    simp only [f']
    rw [L1.norm_of_fun_eq_integral_norm]
    exact integral_congr_ae (ae_of_all _ fun x => by
      change ‖exp (∑ j, W j ρ x)‖ = exp (∑ j, W j ρ x)
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)])
  have hK : ∀ j, J j ⊆ Finset.univ.biUnion J := fun j =>
    subset_biUnion_of_mem J (mem_univ j)
  have hAK : ∀ ρ ρ' : ι → X, (∀ k ∈ Finset.univ.biUnion J, ρ k = ρ' k) →
      ∀ x, exp (∑ j, W j ρ x) = exp (∑ j, W j ρ' x) := fun ρ ρ' hρ x =>
    congrArg exp (sum_congr rfl fun j _ => hWJ j ρ ρ' x fun k hk => hρ k (hK j hk))
  have hfK : ∀ ρ ρ' : ι → X, (∀ k ∈ Finset.univ.biUnion J, ρ k = ρ' k) → f ρ = f ρ' :=
    fun ρ ρ' hρ => by
      simp only [f]; congr 1; funext x; exact hAK ρ ρ' hρ x
  have hf'K : ∀ ρ ρ' : ι → X, (∀ k ∈ Finset.univ.biUnion J, ρ k = ρ' k) → f' ρ = f' ρ' :=
    fun ρ ρ' hρ => by
      simp only [f']
      rw [Integrable.toL1_eq_toL1_iff]
      exact ae_of_all _ fun x => hAK ρ ρ' hρ x
  have hQ0 : ∀ i, 0 ≤ ∑ j, if i ∈ J j then exp (2 * S j) - 1 else 0 := fun i =>
    sum_nonneg fun j _ => by
      split_ifs
      · linarith [one_le_exp (by linarith [hS0 j] : 0 ≤ 2 * S j)]
      · exact le_rfl
  have hstep : ∀ i ∈ Finset.univ.biUnion J, ∀ ρ ρ' : ι → X, (∀ j, j ≠ i → ρ j = ρ' j) →
      ‖f' ρ - f' ρ'‖ ≤ (∑ j, if i ∈ J j then exp (2 * S j) - 1 else 0) * f ρ ∧
        |f ρ - f ρ'| ≤ (∑ j, if i ∈ J j then exp (2 * S j) - 1 else 0) * f ρ := by
    intro i hi ρ ρ' hρ
    obtain ⟨j₀, -, hj₀⟩ := mem_biUnion.1 hi
    rw [sum_ite_mem_eq_of_mem hJ (fun j => exp (2 * S j) - 1) hj₀]
    have hq := abs_exp_sum_sub_exp_sum_le hJ hWJ hWS j₀ hj₀ ρ ρ' hρ
    refine ⟨?_, abs_integral_sub_integral_le_of_abs_sub_le (hAi ρ) (hAi ρ') hq⟩
    have e : f' ρ - f' ρ' = (((hAi ρ).sub (hAi ρ')).toL1
        ((fun x => exp (∑ j, W j ρ x)) - fun x => exp (∑ j, W j ρ' x))) :=
      (Integrable.toL1_sub _ _ (hAi ρ) (hAi ρ')).symm
    rw [e, L1.norm_of_fun_eq_integral_norm]
    calc ∫ x, ‖((fun x => exp (∑ j, W j ρ x)) - fun x => exp (∑ j, W j ρ' x)) x‖ ∂η'
        ≤ ∫ x, (exp (2 * S j₀) - 1) * exp (∑ j, W j ρ x) ∂η' :=
          integral_mono (((hAi ρ).sub (hAi ρ')).norm) ((hAi ρ).const_mul _) fun x => by
            simpa only [Pi.sub_apply, Real.norm_eq_abs] using hq x
      _ = _ := integral_const_mul _ _
  obtain ⟨hint, hbound⟩ := h.integral_norm_gibbs_ratio_sub_diag_le hr hθm hθ hN lam hlam
    (K := Finset.univ.biUnion J) hfm hf'm hfb hf0 (fun ρ => (hnorm ρ).le) hfK hf'K
    (Q := fun i => ∑ j, if i ∈ J j then exp (2 * S j) - 1 else 0) (fun i _ => hQ0 i) hstep
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp (measurable_const.prodMk measurable_id)
  have hdiag : Measurable fun τ : ι → ι → X => fun j => τ j j :=
    measurable_pi_iff.2 fun j => (measurable_pi_apply j).comp (measurable_pi_apply j)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun x =>
    abs_nonneg _) hint (ae_of_all _ fun ω => ?_)) ?_
  · -- the duality bound for a fixed disorder
    have hEm := measurable_dilutedEnergy p hθm' (fun I => (ω I).1) (fun I => (ω I).2)
    have hEbd : ∀ ρ : ι → X, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) ρ ≤
        ∑ I, ∑ k ∈ range (ω I).1, Sθ ((ω I).2 k) := fun ρ =>
      le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ ρ)
    have hGp := isProbabilityMeasure_tilted_of_ae_le hEm.aemeasurable (ae_of_all _ hEbd)
      (μ := Measure.pi fun _ : ι => η)
    set G := (Measure.pi fun _ : ι => η).tilted
      (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) with hG
    have hmapx : ∀ x, ∫ ρ, exp (∑ j, W j ρ x) ∂((Measure.pi fun _ : ι => G).map fun τ j => τ j j) =
        ∫ τ, exp (∑ j, W j (fun k => τ k k) x) ∂Measure.pi fun _ : ι => G := fun x =>
      integral_map hdiag.aemeasurable
        (hAm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hmapf : ∫ ρ, f ρ ∂((Measure.pi fun _ : ι => G).map fun τ j => τ j j) =
        ∫ τ, f (fun j => τ j j) ∂Measure.pi fun _ : ι => G :=
      integral_map hdiag.aemeasurable hfm.aestronglyMeasurable
    have hmapf' : ∫ ρ, (hAi ρ).toL1 (fun x => exp (∑ j, W j ρ x))
          ∂((Measure.pi fun _ : ι => G).map fun τ j => τ j j) =
        ∫ τ, (hAi (fun j => τ j j)).toL1 (fun x => exp (∑ j, W j (fun k => τ k k) x))
          ∂Measure.pi fun _ : ι => G :=
      integral_map hdiag.aemeasurable hf'm.aestronglyMeasurable
    have hint' : ∀ (μ' : Measure (ι → X)) [IsProbabilityMeasure μ'],
        Integrable (Function.uncurry fun ρ x => exp (∑ j, W j ρ x)) (μ'.prod η') := fun μ' _ =>
      Integrable.of_bound hAm.aestronglyMeasurable (exp (∑ j, S j)) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        change |exp (∑ j, W j z.1 z.2)| ≤ _
        rw [abs_of_pos (exp_pos _)]; exact hAb _ _)
    have hdp : IsProbabilityMeasure ((Measure.pi fun _ : ι => G).map fun τ j => τ j j) :=
      inferInstance
    have hd := integral_abs_sub_integral_le_norm_sub_integral_toL1 (ν := η')
      (μ₁ := G) (μ₂ := (Measure.pi fun _ : ι => G).map fun τ j => τ j j)
      (F := fun ρ x => exp (∑ j, W j ρ x)) hAm (hint' G) (hint' _) hAi
      hf'm.aestronglyMeasurable hf'm.aestronglyMeasurable
      (∫ ρ, f ρ ∂G)⁻¹ (∫ ρ, f ρ ∂((Measure.pi fun _ : ι => G).map fun τ j => τ j j))⁻¹
    rw [hmapf, hmapf'] at hd
    simp only [hmapx] at hd
    simpa only [div_eq_inv_mul] using hd
  · refine hbound.trans_eq ?_
    have hcard : (Finset.univ.biUnion J).card = ∑ j, (J j).card :=
      card_biUnion fun a _ b _ hab => hJ hab
    rw [← sum_div, ← mul_sum, sum_biUnion_sum_ite_eq J (fun j => exp (2 * S j) - 1), hcard]
    push_cast
    ring

end SpinGlasses

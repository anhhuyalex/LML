/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Nat.ChooseDifference
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityCloudOperator
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityRatioExchange
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SiteLawOrderIso
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousMarkLawCanonical
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousUnaryClauses

/-!
# Theorem 6.7.9: the moments of `μ_N` are asymptotically invariant under `T`

For the diluted continuous-spin model on sites `ι N` with Gaussian spin law, the law
`μ_N = siteLaw[η, θ, ν, lam N, i N]` of the Gibbs density of a spin satisfies
`E ∏_s ∫ f_s Y dη (Y ~ μ_N) - E ∏_s ∫ f_s Y dη (Y ~ T_γ μ_N) → 0` (Talagrand's (6.203)-(6.204)),
when `lam N * C(|ι N| - 1, q) → γ`. The system `ι N` is the system of the sites other than the
cavity site `⊤` of the system `WithTop (ι N)`, up to the order isomorphism `i ↦ some i`; Lemma
6.7.11, the exchange (6.208) and Lemma 6.7.12 are applied there.

## Main declarations

* `SpinGlasses.MarkLawSymmetric.tendsto_integral_siteLaw_prod_sub_continuousSpinOperator`:
  Theorem 6.7.9 in the form of the hypothesis `h679` of
  `tendsto_transportCost_continuousSpinOperator_of_gibbs_moments`.
* `SpinGlasses.MarkLawSymmetric.tendsto_transportCost_continuousSpinOperator_siteLaw`:
  Theorem 6.7.13 (6.220) for the Gaussian spin law, with no moment hypothesis.
* `SpinGlasses.siteLaw_comp_marks`: `μ_N` only depends on the law of the function-valued mark.
* `SpinGlasses.tendsto_integral_siteLaw_prod_sub_continuousSpinOperator_of_law`,
  `SpinGlasses.tendsto_transportCost_continuousSpinOperator_siteLaw_of_law`: the same two results
  with the symmetry in the function law form `ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ` (the
  canonical model `ConcaveLipschitzMarks` of the marks, as for Theorem 6.7.8).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorems 6.7.9, 6.7.13.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

universe u1

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T]

/-- **The rate of the system with one more site.** If `n_N → ∞` and `lam_N C(n_N - 1, q) → γ`,
then `lam_N C(n_N, q) → γ`, since `C(n, q) = C(n - 1, q) n / (n - q)`. -/
theorem tendsto_mul_choose_succ {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (lam : ℕ → ℝ≥0)
    {q : ℕ} {γ : ℝ≥0}
    (h : Tendsto (fun N => lam N * ((n N - 1).choose q : ℝ≥0)) atTop (𝓝 γ)) :
    Tendsto (fun N => lam N * ((n N).choose q : ℝ≥0)) atTop (𝓝 γ) := by
  rw [← NNReal.tendsto_coe] at h ⊢
  have hg : Tendsto (fun N => ((n N - q : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat q).comp hn)
  have hr : Tendsto (fun N => 1 + (q : ℝ) / ((n N - q : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop hg).const_add (1 : ℝ)
  have := h.mul hr
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [hn.eventually_gt_atTop q] with N hN
  obtain ⟨m, hm⟩ : ∃ m, n N = m + 1 := ⟨n N - 1, by omega⟩
  have hq : q ≤ m + 1 := by omega
  have hpos : (0 : ℝ) < ((m + 1 - q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1 - q)
  have hc := Nat.cast_choose_mul_succ_eq (R := ℝ) (n := m) (k := q) hq
  have hsub : ((m + 1 - q : ℕ) : ℝ) = (m : ℝ) + 1 - q := by
    rw [Nat.cast_sub hq, Nat.cast_add_one]
  have hnq : ((m + 1 - q : ℕ) : ℝ) + q = (m : ℝ) + 1 := by rw [hsub, sub_add_cancel]
  rw [← hsub] at hc
  simp only [NNReal.coe_mul, NNReal.coe_natCast, hm, Nat.add_sub_cancel]
  rw [one_add_div hpos.ne', hnq, mul_assoc, mul_div_assoc', hc, mul_div_assoc,
    div_self hpos.ne', mul_one]

/-- The sites `i ↦ some i` of `ι` are the sites of `WithTop ι` other than `⊤`. -/
noncomputable def orderIsoWithTopNeTop (ι : Type*) [LinearOrder ι] :
    ι ≃o {j : WithTop ι // j ∉ ({⊤} : Finset (WithTop ι))} :=
  StrictMono.orderIsoOfSurjective (fun i => ⟨(i : WithTop ι), by simp⟩)
    (fun _ _ h => WithTop.coe_lt_coe.2 h)
    (fun j => by
      obtain ⟨j, hj⟩ := j
      induction j using WithTop.recTopCoe with
      | top => simp at hj
      | coe k => exact ⟨k, rfl⟩)

/-- **Theorem 6.7.9 (6.203)-(6.204).** For the diluted continuous-spin model on the sites `ι N`
with Gaussian spin law `η = 𝒩(0, w)`, `w > 0`, clauses of `q + 1 ≥ 2` sites with marks `θ_t`
non positive, concave and `A`-Lipschitz for the `ℓ¹` distance, `E θ(0)^2 < ∞`, the law of the
marks invariant under permutations of the slots, `|ι N| → ∞`, and a Poisson rate with
`lam N * C(|ι N| - 1, q) → γ` (the mean number of clauses through a site), the law
`μ_N = siteLaw[η, θ, ν, lam N, i N]` of the Gibbs density of the spin `i N` satisfies
`E ∏_s ∫ f_s Y dη (Y ~ μ_N) - E ∏_s ∫ f_s Y dη (Y ~ T_γ μ_N) → 0` for every finite list of
continuous `f_s` with `‖f_s‖ ≤ 1`: the hypothesis `h679` of
`tendsto_transportCost_continuousSpinOperator_of_gibbs_moments`. -/
theorem MarkLawSymmetric.tendsto_integral_siteLaw_prod_sub_continuousSpinOperator
    {ι : ℕ → Type u1} [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] (i : ∀ N, ι N) {q : ℕ}
    (hq : 1 ≤ q) {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0}
    (hθm : ∀ s, Measurable fun t => θ t s) (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) (hsym : MarkLawSymmetric (q + 1) θ ν) {w : ℝ≥0}
    (hw : w ≠ 0) [MeasurableSpace (Lp ℝ 1 (gaussianReal 0 w))]
    [BorelSpace (Lp ℝ 1 (gaussianReal 0 w))]
    (hcard : Tendsto (fun N => Fintype.card (ι N)) atTop atTop) (lam : ℕ → ℝ≥0) {γ : ℝ≥0}
    (hrate : Tendsto (fun N => lam N * ((Fintype.card (ι N) - 1).choose q : ℝ≥0)) atTop
      (𝓝 γ))
    (l : List {f : ℝ →ᵇ ℝ // ‖f‖ ≤ 1}) :
    Tendsto (fun N =>
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂gaussianReal 0 w).prod
        ∂siteLaw[gaussianReal 0 w, θ, ν, lam N, i N] -
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂gaussianReal 0 w).prod
        ∂(continuousSpinOperator (gaussianReal 0 w) θ ν γ
          siteLaw[gaussianReal 0 w, θ, ν, lam N, i N])) atTop (𝓝 0) := by
  have hθjoint := measurable_uncurry_of_abs_sub_le hθm hA
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθjoint.comp measurable_prodMk_left
  set f : Fin l.length → ℝ → ℝ := fun s x => (l[s.1]).1 x with hfdef
  have hf : ∀ s, Continuous (f s) := fun s => (l[s.1]).1.continuous
  have hfb : ∀ s x, |f s x| ≤ 1 := fun s x => by
    simpa [Real.norm_eq_abs] using ((l[s.1]).1.norm_coe_le_norm x).trans (l[s.1]).2
  have hprod : ∀ Y : Lp ℝ 1 (gaussianReal 0 w),
      (l.map fun f => ∫ x, f.1 x * Y x ∂gaussianReal 0 w).prod =
        ∏ s, ∫ x, f s x * Y x ∂gaussianReal 0 w := fun Y =>
    (Fin.prod_univ_fun_getElem l fun f => ∫ x, f.1 x * Y x ∂gaussianReal 0 w).symm
  simp only [hprod]
  -- the system with one more site `⊤`
  let : ∀ N, Fintype (WithTop (ι N)) := fun N => inferInstanceAs (Fintype (Option (ι N)))
  have hcardB : ∀ N, Fintype.card (WithTop (ι N)) = Fintype.card (ι N) + 1 := fun N =>
    Fintype.card_option
  have hcardB' : Tendsto (fun N => Fintype.card (WithTop (ι N))) atTop atTop := by
    simp only [hcardB]
    exact tendsto_atTop_mono (fun N => Nat.le_succ _) hcard
  have hrateB : Tendsto (fun N => lam N * ((Fintype.card (WithTop (ι N)) - 1).choose q : ℝ≥0))
      atTop (𝓝 γ) := by
    simp only [hcardB, Nat.add_sub_cancel]
    exact tendsto_mul_choose_succ hcard lam hrate
  obtain ⟨γ₀, hγ₀⟩ := hrateB.bddAbove_range
  have hb : ∀ N, (i N : WithTop (ι N)) ∉ ({⊤} : Finset (WithTop (ι N))) := fun N => by simp
  have h11 := hsym.tendsto_integral_cavity_prod_div_sub_integral_prod_gibbs
    (ι := fun N => WithTop (ι N)) hq hθm hθc hA hθ0 ν hM hw hf hfb (fun _ => ⊤)
    (fun N => (i N : WithTop (ι N))) (fun _ _ => le_top) hb hcardB' lam
    (fun N => hγ₀ ⟨N, rfl⟩)
  have h12 := hsym.tendsto_integral_cavity_prod_div_sub_continuousSpinOperator
    (ι := fun N => WithTop (ι N)) hq hθm hθc hA hθ0 ν hM hw hf hfb (fun _ => ⊤)
    (fun N => (i N : WithTop (ι N))) (fun _ _ => le_top) hb hcardB' lam hrateB
  have hex := fun N => hsym.integral_prod_div_eval_eq hθjoint hθ0 (lam N) w
    (⊤ : WithTop (ι N)) (i N : WithTop (ι N)) (fun s => (hf s).measurable) hfb
  have key := h12.sub h11
  rw [sub_zero] at key
  -- the Gibbs side as a moment of the site law of the smaller system
  have hHc : Continuous fun Y : Lp ℝ 1 (gaussianReal 0 w) =>
      ∏ s, ∫ x, f s x * Y x ∂gaussianReal 0 w := continuous_finsetProd _ fun s _ =>
    (LipschitzWith.of_dist_le_mul fun Z Z' => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact abs_integral_mul_sub_le (hf s).aestronglyMeasurable (hfb s)
        Z Z').continuous
  have hG : ∀ N, ∫ ω, ∏ s, ∫ σ, f s (σ ⟨i N, hb N⟩) ∂dilutedGibbs (q + 1) θ w ω
      ∂dilutedDisorder {j // j ∉ ({⊤} : Finset (WithTop (ι N)))} (q + 1) ν (lam N) =
      ∫ Y, ∏ s, ∫ x, f s x * Y x ∂gaussianReal 0 w
        ∂siteLaw[gaussianReal 0 w, θ, ν, lam N,
          (⟨i N, hb N⟩ : {j // j ∉ ({⊤} : Finset (WithTop (ι N)))})] := fun N => by
    have hYm : Measurable fun ω : {I : Finset {j // j ∉ ({⊤} : Finset (WithTop (ι N)))} //
        I.card = q + 1} → ℕ × (ℕ → T) => gibbsSiteDensity (q + 1) θ (gaussianReal 0 w)
          (fun I => (ω I).1) (fun I => (ω I).2) ⟨i N, hb N⟩ :=
      (measurable_pi_apply _).comp
        (measurable_gibbsSiteDensity (Sθ := fun _ => 0) (gaussianReal 0 w) hθjoint hθ0)
    rw [integral_map hYm.aemeasurable hHc.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω => Finset.prod_congr rfl fun s _ => ?_)
    rw [integral_mul_gibbsSiteDensity (Sθ := fun _ => 0) (gaussianReal 0 w) _ _ hθmeas hθ0
      (hf s).measurable (hfb s)]
    rfl
  have hsite : ∀ N, siteLaw[gaussianReal 0 w, θ, ν, lam N,
      (⟨i N, hb N⟩ : {j // j ∉ ({⊤} : Finset (WithTop (ι N)))})] =
      siteLaw[gaussianReal 0 w, θ, ν, lam N, i N] := fun N => by
    have h := siteLaw_eq_of_orderIso (gaussianReal 0 w) (orderIsoWithTopNeTop (ι N)).symm
      (Sθ := fun _ => 0) hθjoint hθ0 ν (lam N)
      (orderIsoWithTopNeTop (ι N) (i N))
    rwa [OrderIso.symm_apply_apply] at h
  refine key.congr fun N => ?_
  rw [hex N, hG N, hsite N]
  ring

/-- **The law `μ_N` of the Gibbs density of a site only depends on the law of the
function-valued mark**: for a measurable relabelling `f` of the marks with `θ t = θ' (f t)`,
`θ'` jointly measurable and bounded above, `siteLaw[η, θ, ν, lam, i]` is the corresponding law
for `(θ', ν.map f)`. -/
theorem siteLaw_comp_marks {α T' : Type*} [MeasurableSpace α] [MeasurableSpace T']
    {ι : Type*} [Fintype ι] [LinearOrder ι] (η : Measure α) [IsProbabilityMeasure η]
    [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] {p : ℕ} {θ : T → (Fin p → α) → ℝ}
    {θ' : T' → (Fin p → α) → ℝ} {f : T → T'} (hf : Measurable f) (hθ : ∀ t, θ t = θ' (f t))
    (hθ'm : Measurable (uncurry θ')) {Sθ' : T' → ℝ} (hS : ∀ t x, θ' t x ≤ Sθ' t)
    (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) (i : ι) :
    siteLaw[η, θ, ν, lam, i] = siteLaw[η, θ', ν.map f, lam, i] := by
  have hY : Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T') =>
      gibbsSiteDensity p θ' η (fun I => (ω I).1) (fun I => (ω I).2) i :=
    (measurable_pi_apply i).comp (measurable_gibbsSiteDensity (ι := ι) η hθ'm hS)
  rw [← map_dilutedDisorder_comp_marks hf ν lam,
    Measure.map_map hY (measurable_prodMap_comp_disorder hf)]
  exact congrArg (fun F => Measure.map F (dilutedDisorder ι p ν lam))
    (funext fun ω => gibbsSiteDensity_comp_marks hθ η _ _ i)

/-- **The canonical model of the concave marks of Section 6.7.** For marks `θ` as in Theorem
6.7.9 whose function law is invariant under the slot permutations, the relabelling
`t ↦ θ t ∈ ConcaveLipschitzMarks` is measurable, the canonical marks satisfy the hypotheses of
`MarkLawSymmetric.tendsto_integral_siteLaw_prod_sub_continuousSpinOperator` (coupling form of the
symmetry included), and the site law and the operator `T_γ` applied to it are unchanged. -/
theorem exists_canonical_concaveLipschitzMarks {q : ℕ}
    {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0} (hθm : ∀ s, Measurable fun t => θ t s)
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν)
    (hsym : ∀ ρ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ)
    (η : Measure ℝ) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)] :
    ∃ θK : T → ConcaveLipschitzMarks (q + 1) A, Measurable θK ∧
      IsProbabilityMeasure (ν.map θK) ∧ Integrable (fun f => f.1 0 ^ 2) (ν.map θK) ∧
      MarkLawSymmetric (q + 1) (fun f : ConcaveLipschitzMarks (q + 1) A => f.1) (ν.map θK) ∧
      ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι] (lam γ : ℝ≥0) (i : ι),
        siteLaw[η, θ, ν, lam, i] = siteLaw[η, fun f : ConcaveLipschitzMarks (q + 1) A => f.1,
          ν.map θK, lam, i] ∧
        continuousSpinOperator η θ ν γ siteLaw[η, θ, ν, lam, i] =
          continuousSpinOperator η (fun f : ConcaveLipschitzMarks (q + 1) A => f.1) (ν.map θK) γ
            siteLaw[η, θ, ν, lam, i] := by
  let K := ConcaveLipschitzMarks (q + 1) A
  obtain ⟨θK, hθKm, hθK, hM', hsymK⟩ := exists_measurable_concaveLipschitzMarks
    hθm (fun t => ⟨hθc t, hA t, hθ0 t⟩) ν hM hsym
  have hprob : IsProbabilityMeasure (ν.map θK) :=
    (Measure.isProbabilityMeasure_map_iff hθKm.aemeasurable).2 inferInstance
  have hθm' : ∀ s, Measurable fun f : K => f.1 s := fun s =>
    (measurable_pi_apply s).comp measurable_subtype_coe
  have hjoint := measurable_uncurry_of_abs_sub_le hθm' fun f => f.2.2.1
  have hθj := measurable_uncurry_of_abs_sub_le hθm hA
  refine ⟨θK, hθKm, hprob, hM', hsymK, fun ι _ _ lam γ i =>
    ⟨siteLaw_comp_marks η hθKm hθK hjoint (fun f => f.2.2.2) ν lam i, ?_⟩⟩
  have hY : Measurable fun ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T) =>
      gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) i :=
    (measurable_pi_apply _).comp (measurable_gibbsSiteDensity (Sθ := fun _ => 0) η hθj hθ0)
  have : IsProbabilityMeasure siteLaw[η, θ, ν, lam, i] :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hC : siteLaw[η, θ, ν, lam, i] {g | 0 ≤ᵐ[η] g ∧ ∫ x, g x ∂η = 1} = 1 := by
    have huniv : (fun ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T) =>
        gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) i) ⁻¹'
          {g | 0 ≤ᵐ[η] g ∧ ∫ x, g x ∂η = 1} = Set.univ :=
      Set.eq_univ_of_forall fun ω => gibbsSiteDensity_mem η _ _
        (fun t => hθj.comp measurable_prodMk_left) hθ0 i
    rw [Measure.map_apply hY (isClosed_setOf_ae_nonneg_integral_eq_one _).measurableSet, huniv,
      measure_univ]
  exact continuousSpinOperator_comp_marks η hθKm hθK hjoint (fun f => f.2.2.2) ν γ _
    hC

/-- **Theorem 6.7.9 (6.203)-(6.204) under the function law form of the symmetry.** As
`MarkLawSymmetric.tendsto_integral_siteLaw_prod_sub_continuousSpinOperator`, with the coupling
`MarkLawSymmetric` replaced by the invariance `ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ` of the
law of the function-valued mark under the permutations `ρ` of the slots
(`exists_canonical_concaveLipschitzMarks`). -/
theorem tendsto_integral_siteLaw_prod_sub_continuousSpinOperator_of_law
    {ι : ℕ → Type u1} [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] (i : ∀ N, ι N) {q : ℕ}
    (hq : 1 ≤ q) {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0}
    (hθm : ∀ s, Measurable fun t => θ t s) (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν)
    (hsym : ∀ ρ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ) {w : ℝ≥0}
    (hw : w ≠ 0) [MeasurableSpace (Lp ℝ 1 (gaussianReal 0 w))]
    [BorelSpace (Lp ℝ 1 (gaussianReal 0 w))]
    (hcard : Tendsto (fun N => Fintype.card (ι N)) atTop atTop) (lam : ℕ → ℝ≥0) {γ : ℝ≥0}
    (hrate : Tendsto (fun N => lam N * ((Fintype.card (ι N) - 1).choose q : ℝ≥0)) atTop
      (𝓝 γ))
    (l : List {f : ℝ →ᵇ ℝ // ‖f‖ ≤ 1}) :
    Tendsto (fun N =>
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂gaussianReal 0 w).prod
        ∂siteLaw[gaussianReal 0 w, θ, ν, lam N, i N] -
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂gaussianReal 0 w).prod
        ∂(continuousSpinOperator (gaussianReal 0 w) θ ν γ
          siteLaw[gaussianReal 0 w, θ, ν, lam N, i N])) atTop (𝓝 0) := by
  obtain ⟨θK, -, hP, hM', hsym', hlaw⟩ := exists_canonical_concaveLipschitzMarks hθm hθc hA hθ0 ν
    hM hsym (gaussianReal 0 w)
  have h := MarkLawSymmetric.tendsto_integral_siteLaw_prod_sub_continuousSpinOperator i hq
    (θ := fun f : ConcaveLipschitzMarks (q + 1) A => f.1)
    (fun s => (measurable_pi_apply s).comp measurable_subtype_coe) (fun f => f.2.1)
    (fun f => f.2.2.1) (fun f => f.2.2.2) (ν.map θK) hM' hsym' hw hcard lam hrate l
  refine h.congr fun N => ?_
  rw [(hlaw (ι N) (lam N) γ (i N)).2, (hlaw (ι N) (lam N) γ (i N)).1]

/-- **Theorem 6.7.13 (6.220) for the Gaussian spin law, without moment hypothesis.** Under the
hypotheses of Theorem 6.7.9
(`MarkLawSymmetric.tendsto_integral_siteLaw_prod_sub_continuousSpinOperator`), the transport cost
between `μ_N = siteLaw[η, θ, ν, lam N, i N]` and `T_γ μ_N` tends to `0`: Theorem 6.7.9 supplies the
hypothesis `h679` of `tendsto_transportCost_continuousSpinOperator_of_gibbs_moments`, and the
convergent rate supplies its bound `γ₀`. -/
theorem MarkLawSymmetric.tendsto_transportCost_continuousSpinOperator_siteLaw
    {ι : ℕ → Type u1} [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] (i : ∀ N, ι N) {q : ℕ}
    (hq : 1 ≤ q) {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0}
    (hθm : ∀ s, Measurable fun t => θ t s) (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) (hsym : MarkLawSymmetric (q + 1) θ ν) {w : ℝ≥0}
    (hw : w ≠ 0) [MeasurableSpace (Lp ℝ 1 (gaussianReal 0 w))]
    [BorelSpace (Lp ℝ 1 (gaussianReal 0 w))]
    (hcard : Tendsto (fun N => Fintype.card (ι N)) atTop atTop) (lam : ℕ → ℝ≥0) {γ : ℝ≥0}
    (hrate : Tendsto (fun N => lam N * ((Fintype.card (ι N) - 1).choose q : ℝ≥0)) atTop
      (𝓝 γ)) :
    Tendsto (fun N => transportCost (fun a b : Lp ℝ 1 (gaussianReal 0 w) => edist a b)
      siteLaw[gaussianReal 0 w, θ, ν, lam N, i N]
      (continuousSpinOperator (gaussianReal 0 w) θ ν γ
        siteLaw[gaussianReal 0 w, θ, ν, lam N, i N])) atTop (𝓝 0) := by
  have hθjoint := measurable_uncurry_of_abs_sub_le hθm hA
  obtain ⟨γ₀, hγ₀⟩ := hrate.bddAbove_range
  have hcount : ∀ N, #{I : {I : Finset (ι N) // I.card = q + 1} | i N ∈ I.1} =
      (Fintype.card (ι N) - 1).choose q := fun N => by
    rw [← card_clause_not_disjoint_singleton q (i N), Fintype.card_subtype]
    congr 1
    ext I
    simp [Finset.disjoint_singleton_right]
  exact tendsto_transportCost_continuousSpinOperator_of_gibbs_moments i (gaussianReal 0 w)
    (fun c => integrable_exp_mul_abs_gaussianReal c) hθjoint hA hθ0 ν γ lam γ₀
    (fun N => by rw [hcount N]; exact hγ₀ ⟨N, rfl⟩)
    (hsym.tendsto_integral_siteLaw_prod_sub_continuousSpinOperator i hq hθm hθc hA hθ0 ν hM hw
      hcard lam hrate)

/-- **Theorem 6.7.13 (6.220) for the Gaussian spin law under the function law form of the
symmetry.** As `MarkLawSymmetric.tendsto_transportCost_continuousSpinOperator_siteLaw`, with the
coupling `MarkLawSymmetric` replaced by `ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ`. -/
theorem tendsto_transportCost_continuousSpinOperator_siteLaw_of_law
    {ι : ℕ → Type u1} [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] (i : ∀ N, ι N) {q : ℕ}
    (hq : 1 ≤ q) {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0}
    (hθm : ∀ s, Measurable fun t => θ t s) (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν)
    (hsym : ∀ ρ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ) {w : ℝ≥0}
    (hw : w ≠ 0) [MeasurableSpace (Lp ℝ 1 (gaussianReal 0 w))]
    [BorelSpace (Lp ℝ 1 (gaussianReal 0 w))]
    (hcard : Tendsto (fun N => Fintype.card (ι N)) atTop atTop) (lam : ℕ → ℝ≥0) {γ : ℝ≥0}
    (hrate : Tendsto (fun N => lam N * ((Fintype.card (ι N) - 1).choose q : ℝ≥0)) atTop
      (𝓝 γ)) :
    Tendsto (fun N => transportCost (fun a b : Lp ℝ 1 (gaussianReal 0 w) => edist a b)
      siteLaw[gaussianReal 0 w, θ, ν, lam N, i N]
      (continuousSpinOperator (gaussianReal 0 w) θ ν γ
        siteLaw[gaussianReal 0 w, θ, ν, lam N, i N])) atTop (𝓝 0) := by
  obtain ⟨θK, -, hP, hM', hsym', hlaw⟩ := exists_canonical_concaveLipschitzMarks hθm hθc hA hθ0 ν
    hM hsym (gaussianReal 0 w)
  refine (MarkLawSymmetric.tendsto_transportCost_continuousSpinOperator_siteLaw i hq
    (θ := fun f : ConcaveLipschitzMarks (q + 1) A => f.1)
    (fun s => (measurable_pi_apply s).comp measurable_subtype_coe) (fun f => f.2.1)
    (fun f => f.2.2.1) (fun f => f.2.2.2) (ν.map θK) hM' hsym' hw hcard lam hrate).congr
    fun N => ?_
  rw [(hlaw (ι N) (lam N) γ (i N)).2, (hlaw (ι N) (lam N) γ (i N)).1]

/-- Theorem 6.7.13 for unary clauses. The rate controls the only Poisson count affecting a
site, and each normalized one-site weight is a probability density. -/
theorem tendsto_transportCost_continuousSpinOperator_siteLaw_unary
    {α : Type*} [MeasurableSpace α] (η : Measure α) [IsProbabilityMeasure η]
    [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
    [SecondCountableTopology (Lp ℝ 1 η)] {ι : ℕ → Type u1}
    [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] (i : ∀ N, ι N)
    {θ : T → (Fin 1 → α) → ℝ} {Sθ : T → ℝ} (hθm : Measurable (uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    {lam : ℕ → ℝ≥0} {γ : ℝ≥0} (hrate : Tendsto lam atTop (𝓝 γ)) :
    Tendsto (fun N => transportCost edist
      (siteLaw[η, θ, ν, lam N, i N])
      (continuousSpinOperator η θ ν γ siteLaw[η, θ, ν, lam N, i N])) atTop (𝓝 0) := by
  let D : Lp ℝ 1 η := (exists_ae_nonneg_integral_eq_one (η := η)).choose
  obtain ⟨hD0, hD1⟩ : (0 ≤ᵐ[η] D) ∧ ∫ x, D x ∂η = 1 :=
    (exists_ae_nonneg_integral_eq_one (η := η)).choose_spec
  let F (b : ℕ × (ℕ → T)) : Lp ℝ 1 η := fieldAt[η, θ, 0, b.1, b.2, fun _ => D]
  have hF : Measurable F := measurable_from_prod_countable_right fun r =>
    measurable_continuousSpinField_params_of_le hθm hθ r (X := fun _ => D)
      (fun _ => hD0) (fun _ => hD1)
  have hmem (n : ℕ) (t : ℕ → T) := continuousSpinField_mem_of_le (η := η) (q := 0)
    (fun s => hθm.comp measurable_prodMk_left) hθ n t (X := fun _ => D)
    (fun _ => hD0) (fun _ => hD1)
  let R := Measure.infinitePi fun _ : ℕ => ν
  let P (t : ℝ≥0) := ((poissonMeasure t).prod R).map F
  have hdiam (t : ℕ → T) (n m : ℕ) : edist (F (n, t)) (F (m, t)) ≤ 2 :=
    edist_le_two_of_ae_nonneg_of_integral_eq_one
      (hmem n t).1 (hmem n t).2 (hmem m t).1 (hmem m t).2
  have hlim : Tendsto (fun N => transportCost edist (P (lam N)) (P γ)) atTop (𝓝 0) :=
    tendsto_transportCost_map_poissonMeasure_prod R hF ENNReal.ofNat_ne_top hdiam hrate
  refine hlim.congr fun N => ?_
  let μ₀ := Measure.dirac D
  have hsite : siteLaw[η, θ, ν, lam N, i N] = P (lam N) :=
    (map_gibbsSiteDensity_unary η hθm hθ ν (lam N) μ₀ (i N)).trans
      (continuousSpinOperator_unary_eq_map η ν (lam N) μ₀ hF)
  have hP : IsProbabilityMeasure (P (lam N)) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  rw [hsite, continuousSpinOperator_unary_eq_map η ν γ (P (lam N)) hF]

end SpinGlasses

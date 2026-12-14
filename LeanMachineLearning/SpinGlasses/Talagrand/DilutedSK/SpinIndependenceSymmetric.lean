/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SiteExchangeability
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependenceTheorem
public import LeanMachineLearning.ForMathlib.Combinatorics.InjectiveTupleAverage
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TiltedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMeasureIntegral

/-!
# Theorem 6.7.8 for fixed distinct sites, under the symmetry among the sites

`SpinIndependenceTheorem` proves (6.193) averaged over all tuples of sites. The book states it for
fixed distinct sites `i_1, ..., i_n`, with the decoupled side `E V(<U_j>_x)` for i.i.d. random
densities `X_s` of law `mu_N`, and passes between the two by the symmetry among sites (6.199) and
the counting of the repeated sites (6.200). Both steps need the invariance of the law of the marks
under permutations of the slots (`MarkLawSymmetric`, see `SiteExchangeability`).

## Main declarations

* `SpinGlasses.coupledAt`, `SpinGlasses.decoupledAt`: the quenched and the decoupled quantity of
  (6.193) for fixed sites; `coupledAverage` and `decoupledAverage` are `N^{-n}` times their sums
  over the tuples of sites.
* `SpinGlasses.MarkLawSymmetric.coupledAt_comp`, `decoupledAt_comp`: invariance under permutations
  of the sites; `coupledAt_eq_of_injective`: the quenched quantity is the same for all tuples of
  distinct sites; `decoupledAt_eq`: the decoupled one is the same for all tuples of sites.
* `SpinGlasses.MarkLawSymmetric.exists_abs_coupledAt_sub_decoupledAt_le`: **Theorem 6.7.8 (6.193)
  for fixed distinct sites.** The repeated sites cost `O(n^2 / N)`
  (`Fintype.norm_inv_pow_smul_sum_sub_le`).
* `SpinGlasses.MarkLawSymmetric.decoupledAt_eq_integral_marginals`: the decoupled quantity is the
  average over i.i.d. random site marginals `X_s` of law `mu_N`.
* `SpinGlasses.MarkLawSymmetric.integral_prod_integral_eval_eq`: (6.207), the symmetry between
  sites for a product of Gibbs averages of one site.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Function
open scoped NNReal

universe u1

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} {T : Type*} [MeasurableSpace T]

section Tuple

variable {J S : Type*}

/-- The quenched quantity of (6.193) for the fixed sites `i`: `E V (⟨U j (σ_{i s})_s⟩)_j`. -/
noncomputable def coupledAt (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ) (w : ℝ≥0)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) (U : J → (S → ℝ) → ℝ)
    (V : (J → ℝ) → ℝ) (i : S → ι) : ℝ :=
  ∫ ω, V (fun j => ∫ τ : ι → ℝ, U j (fun s => τ (i s)) ∂dilutedGibbs p θ w ω) ∂P

/-- The decoupled quantity of (6.193) for the fixed sites `i`: the slots carry independent
disorders and independent systems. -/
noncomputable def decoupledAt [Fintype S] (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ) (w : ℝ≥0)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) (U : J → (S → ℝ) → ℝ)
    (V : (J → ℝ) → ℝ) (i : S → ι) : ℝ :=
  ∫ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
    V (fun j => ∫ τ : S → ι → ℝ, U j (fun s => τ s (i s))
      ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ∂Measure.pi fun _ : S => P

/-- `coupledAverage` is `N^{-n}` times the sum of the quantities for fixed sites. -/
theorem coupledAverage_eq_sum_coupledAt [Fintype S] [DecidableEq S] (p : ℕ)
    (θ : T → (Fin p → ℝ) → ℝ) (w : ℝ≥0)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) (U : J → (S → ℝ) → ℝ)
    (V : (J → ℝ) → ℝ) :
    coupledAverage p θ w P U V =
      ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * ∑ i : S → ι, coupledAt p θ w P U V i := rfl

/-- `decoupledAverage` is `N^{-n}` times the sum of the quantities for fixed sites. -/
theorem decoupledAverage_eq_sum_decoupledAt [Fintype S] [DecidableEq S] (p : ℕ)
    (θ : T → (Fin p → ℝ) → ℝ) (w : ℝ≥0)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) (U : J → (S → ℝ) → ℝ)
    (V : (J → ℝ) → ℝ) :
    decoupledAverage p θ w P U V =
      ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * ∑ i : S → ι, decoupledAt p θ w P U V i := rfl

/-- **Site symmetry of the quenched quantity**: relabelling the fixed sites by a permutation of the
sites does not change it. -/
theorem MarkLawSymmetric.coupledAt_comp {θ : T → (Fin p → ℝ) → ℝ} {ν : Measure T}
    [IsProbabilityMeasure ν] (h : MarkLawSymmetric p θ ν) (hθm : Measurable (uncurry θ))
    (lam w : ℝ≥0) {U : J → (S → ℝ) → ℝ} (hU : ∀ j, Measurable (U j)) {V : (J → ℝ) → ℝ}
    (hV : Measurable V) (π : Equiv.Perm ι) (i : S → ι) :
    coupledAt p θ w (dilutedDisorder ι p ν lam) U V (π ∘ i) =
      coupledAt p θ w (dilutedDisorder ι p ν lam) U V i := by
  obtain ⟨Ψ, hΨ, hG⟩ := h.exists_measurePreserving_dilutedGibbs π lam w
  set g : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    V (fun j => ∫ τ : ι → ℝ, U j (fun s => τ ((π ∘ i) s)) ∂dilutedGibbs p θ w ω) with hg
  have hm : Measurable g := by
    refine hV.comp (measurable_pi_iff.2 fun j => ?_)
    exact measurable_integral_dilutedGibbs hθm ((hU j).comp (measurable_pi_iff.2 fun s =>
      measurable_pi_apply ((π ∘ i) s)))
  have hψ : (fun σ : ι → ℝ => σ ∘ π.symm) = ⇑(MeasurableEquiv.arrowCongr' π
      (MeasurableEquiv.refl ℝ)) := rfl
  calc coupledAt p θ w (dilutedDisorder ι p ν lam) U V (π ∘ i)
      = ∫ ω, g ω ∂(dilutedDisorder ι p ν lam).map Ψ := by rw [hΨ.map_eq]; rfl
    _ = ∫ ω, g (Ψ ω) ∂dilutedDisorder ι p ν lam :=
        integral_map hΨ.measurable.aemeasurable hm.aestronglyMeasurable
    _ = coupledAt p θ w (dilutedDisorder ι p ν lam) U V i := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [hg, hG, hψ]
        congr 1
        funext j
        rw [integral_map_equiv]
        refine integral_congr_ae (ae_of_all _ fun τ => congrArg (U j) (funext fun s => ?_))
        exact congrArg τ (π.symm_apply_apply (i s))

/-- **Site symmetry of the decoupled quantity**: relabelling the site read in each slot by a
permutation of the sites that may depend on the slot does not change it. -/
theorem MarkLawSymmetric.decoupledAt_comp [Fintype S] {θ : T → (Fin p → ℝ) → ℝ} {ν : Measure T}
    [IsProbabilityMeasure ν] (h : MarkLawSymmetric p θ ν) (hθm : Measurable (uncurry θ))
    (lam w : ℝ≥0) {U : J → (S → ℝ) → ℝ} (hU : ∀ j, Measurable (U j)) {V : (J → ℝ) → ℝ}
    (hV : Measurable V) (π : S → Equiv.Perm ι) (i : S → ι) :
    decoupledAt p θ w (dilutedDisorder ι p ν lam) U V (fun s => π s (i s)) =
      decoupledAt p θ w (dilutedDisorder ι p ν lam) U V i := by
  choose Ψ hΨ hG using fun π : Equiv.Perm ι => h.exists_measurePreserving_dilutedGibbs π lam w
  have hΨS : MeasurePreserving (fun (ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) s =>
      Ψ (π s) (ω s)) (Measure.pi fun _ : S => dilutedDisorder ι p ν lam)
      (Measure.pi fun _ : S => dilutedDisorder ι p ν lam) :=
    measurePreserving_pi (fun _ : S => dilutedDisorder ι p ν lam)
      (fun _ : S => dilutedDisorder ι p ν lam) (f := fun s => Ψ (π s)) fun s => hΨ (π s)
  have hψ : ∀ π' : Equiv.Perm ι, (fun σ : ι → ℝ => σ ∘ π'.symm) =
      ⇑(MeasurableEquiv.arrowCongr' π' (MeasurableEquiv.refl ℝ)) := fun _ => rfl
  set g : (S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    V (fun j => ∫ τ : S → ι → ℝ, U j (fun s => τ s (π s (i s)))
      ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) with hg
  have hm : Measurable g := by
    refine hV.comp (measurable_pi_iff.2 fun j => ?_)
    exact measurable_integral_pi_dilutedGibbs hθm (g := fun τ : S → ι → ℝ =>
      U j (fun s => τ s (π s (i s)))) ((hU j).comp (measurable_pi_iff.2 fun s =>
        (measurable_pi_apply _).comp (measurable_pi_apply s)))
  calc decoupledAt p θ w (dilutedDisorder ι p ν lam) U V (fun s => π s (i s))
      = ∫ ω, g ω ∂(Measure.pi fun _ : S => dilutedDisorder ι p ν lam).map
          (fun (ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) s => Ψ (π s) (ω s)) := by
        rw [hΨS.map_eq]; rfl
    _ = ∫ ω, g (fun s => Ψ (π s) (ω s)) ∂Measure.pi fun _ : S => dilutedDisorder ι p ν lam :=
        integral_map hΨS.measurable.aemeasurable hm.aestronglyMeasurable
    _ = decoupledAt p θ w (dilutedDisorder ι p ν lam) U V i := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [hg, hG, hψ]
        congr 1
        funext j
        rw [← Measure.pi_map_pi (fun s => (MeasurableEquiv.arrowCongr' (π s)
          (MeasurableEquiv.refl ℝ)).measurable.aemeasurable)]
        refine (integral_map_equiv (MeasurableEquiv.piCongrRight fun s : S =>
          MeasurableEquiv.arrowCongr' (π s) (MeasurableEquiv.refl ℝ))
          (μ := Measure.pi fun s => dilutedGibbs p θ w (ω s))
          (fun τ : S → ι → ℝ => U j (fun s => τ s (π s (i s))))).trans ?_
        refine integral_congr_ae (ae_of_all _ fun τ => congrArg (U j) (funext fun s => ?_))
        exact congrArg (τ s) ((π s).symm_apply_apply (i s))

/-- **The decoupled quantity does not depend on the sites at all**: the slots carry independent
disorders, and by the symmetry among the sites every site has the same law. -/
theorem MarkLawSymmetric.decoupledAt_eq [Fintype S] {θ : T → (Fin p → ℝ) → ℝ} {ν : Measure T}
    [IsProbabilityMeasure ν] (h : MarkLawSymmetric p θ ν) (hθm : Measurable (uncurry θ))
    (lam w : ℝ≥0) {U : J → (S → ℝ) → ℝ} (hU : ∀ j, Measurable (U j)) {V : (J → ℝ) → ℝ}
    (hV : Measurable V) (i i' : S → ι) :
    decoupledAt p θ w (dilutedDisorder ι p ν lam) U V i' =
      decoupledAt p θ w (dilutedDisorder ι p ν lam) U V i := by
  rw [← h.decoupledAt_comp hθm lam w hU hV (fun s => Equiv.swap (i s) (i' s)) i]
  exact congrArg _ (funext fun s => (Equiv.swap_apply_left _ _).symm)

/-- The quenched quantity does not depend on the fixed distinct sites. -/
theorem MarkLawSymmetric.coupledAt_eq_of_injective [Finite S] {θ : T → (Fin p → ℝ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (h : MarkLawSymmetric p θ ν)
    (hθm : Measurable (uncurry θ)) (lam w : ℝ≥0) {U : J → (S → ℝ) → ℝ}
    (hU : ∀ j, Measurable (U j)) {V : (J → ℝ) → ℝ} (hV : Measurable V) {i i' : S → ι}
    (hi : Injective i) (hi' : Injective i') :
    coupledAt p θ w (dilutedDisorder ι p ν lam) U V i' =
      coupledAt p θ w (dilutedDisorder ι p ν lam) U V i := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair i i' hi hi'
  rw [← h.coupledAt_comp hθm lam w hU hV π i]
  exact congrArg _ (funext hπ).symm

/-- A bound for `V` on the cube bounds the quenched quantity. -/
theorem abs_coupledAt_le {θ : T → (Fin p → ℝ) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν]
    (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0) (lam w : ℝ≥0) {U : J → (S → ℝ) → ℝ}
    {C : ℝ} (hUb : ∀ j x, |U j x| ≤ C) {V : (J → ℝ) → ℝ} {M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hV : ∀ y : J → ℝ, (∀ j, |y j| ≤ C) → |V y| ≤ M) (i : S → ι) :
    |coupledAt p θ w (dilutedDisorder ι p ν lam) U V i| ≤ M := by
  have := norm_integral_le_of_forall_norm_le (ρ := dilutedDisorder ι p ν lam) hM
    (Y := fun ω => V (fun j => ∫ τ : ι → ℝ, U j (fun s => τ (i s)) ∂dilutedGibbs p θ w ω))
    fun ω => by
    rw [Real.norm_eq_abs]
    refine hV _ fun j => ?_
    have hG := isProbabilityMeasure_dilutedGibbs hθm hθ0 (p := p) (w := w) ω
    have := norm_integral_le_of_forall_norm_le (ρ := dilutedGibbs p θ w ω) hC
      (Y := fun τ : ι → ℝ => U j (fun s => τ (i s))) fun τ => by
      rw [Real.norm_eq_abs]; exact hUb j _
    simpa only [Real.norm_eq_abs] using this
  simpa only [Real.norm_eq_abs, coupledAt] using this

/-- A bound for `V` on the cube bounds the decoupled quantity. -/
theorem abs_decoupledAt_le {ι J S : Type*} [Fintype ι] [LinearOrder ι] [Fintype S] {p : ℕ}
    {θ : T → (Fin p → ℝ) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν]
    (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0) (lam w : ℝ≥0)
    {U : J → (S → ℝ) → ℝ} {C : ℝ} (hUb : ∀ j x, |U j x| ≤ C) {V : (J → ℝ) → ℝ} {M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hV : ∀ y : J → ℝ, (∀ j, |y j| ≤ C) → |V y| ≤ M) (i : S → ι) :
    |decoupledAt p θ w (dilutedDisorder ι p ν lam) U V i| ≤ M := by
  have := norm_integral_le_of_forall_norm_le
    (ρ := Measure.pi fun _ : S => dilutedDisorder ι p ν lam) hM
    (Y := fun ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T) => V (fun j =>
      ∫ τ : S → ι → ℝ, U j (fun s => τ s (i s)) ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)))
    fun ω => by
    rw [Real.norm_eq_abs]
    refine hV _ fun j => ?_
    have : ∀ s, IsProbabilityMeasure (dilutedGibbs p θ w (ω s)) := fun s =>
      isProbabilityMeasure_dilutedGibbs hθm hθ0 _
    have := norm_integral_le_of_forall_norm_le
      (ρ := Measure.pi fun s => dilutedGibbs p θ w (ω s)) hC
      (Y := fun τ : S → ι → ℝ => U j (fun s => τ s (i s))) fun τ => by
      rw [Real.norm_eq_abs]; exact hUb j _
    simpa only [Real.norm_eq_abs] using this
  simpa only [Real.norm_eq_abs, decoupledAt] using this

end Tuple

section Main

variable {J S : Type*} [Fintype S]

/-- **Theorem 6.7.8 (6.193) for fixed distinct sites, under the symmetry among sites.** Let `θ` be
concave and non positive, `A`-Lipschitz (6.173) with `E θ(0)² < ∞` (6.178), with the law of the
marks invariant under permutations of the slots, `p ≥ 1`, `lam binom(N - 1, p - 1) ≤ γ₀`, `U j`
continuous bounded observables of `|S|` spins and `V` continuous. Then for `N` large and *every*
tuple `i` of distinct sites, the quenched quantity `E V (⟨U j (σ_{i s})_s⟩)_j` and the decoupled one
(independent disorders, i.i.d. random site densities) differ by at most `ε`. -/
theorem MarkLawSymmetric.exists_abs_coupledAt_sub_decoupledAt_le [Finite J] {p : ℕ}
    (hp : 1 ≤ p) {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : ∀ s, Measurable fun t => θ t s)
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) (hsym : MarkLawSymmetric p θ ν) {w : ℝ≥0}
    (hw : w ≠ 0) {U : J → (S → ℝ) → ℝ} (hUc : ∀ j, Continuous (U j)) {C : ℝ}
    (hUb : ∀ j x, |U j x| ≤ C) {V : (J → ℝ) → ℝ} (hV : Continuous V) {γ₀ : ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], N₀ ≤ Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      ∀ i : S → ι, Function.Injective i →
      |coupledAt p θ w (dilutedDisorder ι p ν lam) U V i -
        decoupledAt p θ w (dilutedDisorder ι p ν lam) U V i| ≤ ε := by
  classical
  cases nonempty_fintype J
  obtain ⟨N₁, hN₁⟩ := exists_abs_coupledAverage_sub_decoupledAverage_le hp hθm hθc hA hθ0 ν hM hw
    hUc hUb hV (γ₀ := γ₀) (ε := ε / 2) (by positivity)
  have hθjoint := measurable_uncurry_of_abs_sub_le hθm hA
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ_pi fun _ : J =>
    isCompact_Icc (a := -|C|) (b := |C|)).exists_bound_of_continuousOn hV.continuousOn
  set M : ℝ := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hVb : ∀ y : J → ℝ, (∀ j, |y j| ≤ |C|) → |V y| ≤ M := fun y hy => by
    have := hM₀ y (fun j _ => abs_le.1 (hy j))
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hUb' : ∀ j x, |U j x| ≤ |C| := fun j x => (hUb j x).trans (le_abs_self C)
  set n := Fintype.card S with hn
  refine ⟨max (max N₁ ⌈4 * M * n ^ 2 / ε⌉₊) (n + 1), fun ι _ _ hN lam hlam i hi => ?_⟩
  have hN1 : N₁ ≤ Fintype.card ι := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : ⌈4 * M * n ^ 2 / ε⌉₊ ≤ Fintype.card ι :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : n + 1 ≤ Fintype.card ι := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (Nat.succ_pos n).trans_le hN3
  have hn' : n ≤ Fintype.card ι := (Nat.le_succ n).trans hN3
  have hcount : 2 * M * (n * (n - 1) / Fintype.card ι) ≤ ε / 2 := by
    have h1 : 4 * M * n ^ 2 / ε ≤ Fintype.card ι := (Nat.le_ceil _).trans (by exact_mod_cast hN2)
    rw [div_le_iff₀ hε] at h1
    have h2 : (n : ℝ) * (n - 1) ≤ n ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [mul_div_assoc', div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_nonneg hM0 (sub_nonneg.2 h2)]
  have hmain := hN₁ ι hN1 lam hlam
  have hU : ∀ j, Measurable (U j) := fun j => (hUc j).measurable
  have h1 := Fintype.norm_inv_pow_smul_sum_sub_le (S := S) (ι := ι)
    (fun u => coupledAt p θ w (dilutedDisorder ι p ν lam) U V u) (M := M)
    (c := coupledAt p θ w (dilutedDisorder ι p ν lam) U V i)
    (fun u => (Real.norm_eq_abs _).le.trans (abs_coupledAt_le hθjoint hθ0 lam w hUb' hC0 hM0 hVb u))
    ((Real.norm_eq_abs _).le.trans (abs_coupledAt_le hθjoint hθ0 lam w hUb' hC0 hM0 hVb i))
    (fun u hu => hsym.coupledAt_eq_of_injective hθjoint lam w hU hV.measurable hi hu) hn'
  simp only [Real.norm_eq_abs, smul_eq_mul] at h1
  have hd : decoupledAverage p θ w (dilutedDisorder ι p ν lam) U V =
      decoupledAt p θ w (dilutedDisorder ι p ν lam) U V i := by
    rw [decoupledAverage_eq_sum_decoupledAt,
      Finset.sum_congr rfl fun u _ => hsym.decoupledAt_eq hθjoint lam w hU hV.measurable i u,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
    push_cast
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [← coupledAverage_eq_sum_coupledAt] at h1
  rw [← hd]
  rw [← hn] at h1
  have e1 := abs_sub_le (coupledAt p θ w (dilutedDisorder ι p ν lam) U V i)
    (coupledAverage p θ w (dilutedDisorder ι p ν lam) U V)
    (decoupledAverage p θ w (dilutedDisorder ι p ν lam) U V)
  linarith [abs_sub_comm (coupledAt p θ w (dilutedDisorder ι p ν lam) U V i)
    (coupledAverage p θ w (dilutedDisorder ι p ν lam) U V)]

end Main

section Marginal

variable {J S : Type*} [Fintype S]

/-- **The decoupled quantity is the average over i.i.d. random site marginals** (the right side of
(6.193)): under the symmetry among the sites, `E V (⟨U j⟩_x)` for independent copies `X_s` of the
Gibbs marginal of one site, whose law `μ_N` does not depend on the site. -/
theorem MarkLawSymmetric.decoupledAt_eq_integral_marginals {θ : T → (Fin p → ℝ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (h : MarkLawSymmetric p θ ν)
    (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0) (lam w : ℝ≥0) [Finite J]
    {U : J → (S → ℝ) → ℝ} (hU : ∀ j, Measurable (U j)) {V : (J → ℝ) → ℝ}
    (hV : Measurable V) (x : ι) (i : S → ι) :
    decoupledAt p θ w (dilutedDisorder ι p ν lam) U V i =
      ∫ X : S → Measure ℝ, V (fun j => ∫ y, U j y ∂Measure.pi X)
        ∂Measure.pi fun _ : S => (dilutedDisorder ι p ν lam).map
          (fun ω => (dilutedGibbs p θ w ω).map (fun σ => σ x)) := by
  set κ : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → Measure ℝ := fun ω =>
    (dilutedGibbs p θ w ω).map (fun σ => σ x) with hκ
  have hκm : Measurable κ := measurable_map_eval_dilutedGibbs hθm x
  have hκp : ∀ ω, IsProbabilityMeasure (κ ω) := fun ω => by
    have := isProbabilityMeasure_dilutedGibbs hθm hθ0 (p := p) (w := w) ω
    infer_instance
  rw [h.decoupledAt_eq hθm lam w hU hV (fun _ => x) i]
  set Xmap : (S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → S → Measure ℝ :=
    fun ω s => κ (ω s) with hXmap
  have hXm : Measurable Xmap := measurable_pi_iff.2 fun s => hκm.comp (measurable_pi_apply s)
  have hmap : (Measure.pi fun _ : S => dilutedDisorder ι p ν lam).map Xmap =
      Measure.pi fun _ : S => (dilutedDisorder ι p ν lam).map κ :=
    Measure.pi_map_pi (μ := fun _ : S => dilutedDisorder ι p ν lam) (f := fun _ => κ)
      fun _ => hκm.aemeasurable
  rw [← hmap]
  have hae : ∀ᵐ X ∂(Measure.pi fun _ : S => dilutedDisorder ι p ν lam).map Xmap,
      ∀ s, IsProbabilityMeasure (X s) := by
    have hset : MeasurableSet {X : S → Measure ℝ | ∀ s, IsProbabilityMeasure (X s)} := by
      have : {X : S → Measure ℝ | ∀ s, IsProbabilityMeasure (X s)} =
          ⋂ s, (fun X : S → Measure ℝ => X s) ⁻¹' {m | IsProbabilityMeasure m} := by
        ext X; simp
      rw [this]
      exact MeasurableSet.iInter fun s =>
        (measurable_pi_apply s) measurableSet_isProbabilityMeasure
    exact (ae_map_iff hXm.aemeasurable hset).2 (ae_of_all _ fun ω s => hκp _)
  rw [integral_map hXm.aemeasurable]
  · simp only [decoupledAt]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hXmap]
    congr 1
    funext j
    have hmp := Measure.pi_map_pi (μ := fun s => dilutedGibbs p θ w (ω s))
      (f := fun _ : S => fun σ : ι → ℝ => σ x) fun _ => (measurable_pi_apply x).aemeasurable
    rw [show (fun s => κ (ω s)) = fun s => (dilutedGibbs p θ w (ω s)).map (fun σ => σ x) from rfl,
      ← hmp]
    exact (integral_map (measurable_pi_iff.2 fun s => (measurable_pi_apply x).comp
      (measurable_pi_apply s)).aemeasurable (hU j).aestronglyMeasurable).symm
  · exact (aemeasurable_comp_integral_measure_pi hae hU hV).aestronglyMeasurable

/-- **Symmetry between sites for a product of Gibbs averages (6.207).** Under the symmetry of the
marks, `E ∏_j ⟨f_j(σ_x)⟩` does not depend on the site `x` (the book applies this to the
`(N+1)`-spin system and the sites `1` and `N + 1`). -/
theorem MarkLawSymmetric.integral_prod_integral_eval_eq {θ : T → (Fin p → ℝ) → ℝ} {ν : Measure T}
    [IsProbabilityMeasure ν] (h : MarkLawSymmetric p θ ν) (hθm : Measurable (uncurry θ))
    (lam w : ℝ≥0) [Fintype J] {f : J → ℝ → ℝ} (hf : ∀ j, Measurable (f j)) (x x' : ι) :
    ∫ ω, ∏ j, ∫ σ : ι → ℝ, f j (σ x') ∂dilutedGibbs p θ w ω ∂dilutedDisorder ι p ν lam =
      ∫ ω, ∏ j, ∫ σ : ι → ℝ, f j (σ x) ∂dilutedGibbs p θ w ω ∂dilutedDisorder ι p ν lam := by
  have := h.coupledAt_comp hθm lam w (S := Unit) (U := fun j y => f j (y ()))
    (fun j => (hf j).comp (measurable_pi_apply ())) (V := fun y : J → ℝ => ∏ j, y j)
    (Finset.measurable_prod _ fun j _ => measurable_pi_apply j) (Equiv.swap x x')
    (fun _ => x)
  simpa [coupledAt, Function.comp_def, Equiv.swap_apply_left] using this

end Marginal

end SpinGlasses

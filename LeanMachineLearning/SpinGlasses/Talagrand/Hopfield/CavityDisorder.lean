/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FreshReplicas
public import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun
public import Mathlib.Probability.HasLaw

/-!
# The cavity disorder and the last pattern row (Talagrand, Section 4.6)

Talagrand, *Spin Glasses*, Section 4.6. The patterns of the system with sites `Option ι` form a
pivot array `ζ : Option ι × κ → Ω → γ`: the column `k₀` is constant and the other entries are
independent with law `ν`. The cavity method treats the patterns of the old sites `some i` (the
cavity disorder) as fixed and averages over the last row `η_{none, k}` (the book's `η_k`), which in
the interpolation (4.181) is a uniform sign vector independent of everything else.

* `integral_comp_cavity_row_eq`: for a function `G` of the cavity array and of the last row that
  ignores the pivot entry of the row, `E G(cavity, row) = E_ω ∫ G(cavity ω, e) dν^{⊗κ}(e)`. The
  row is independent of the cavity array, and its off-pivot coordinates have law `ν^{⊗(κ \ k₀)}`,
  the marginal of `ν^{⊗κ}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {Ω ι κ γ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace γ]

/-- **Splitting off the last pattern row** (Talagrand, Section 4.6, the average `E` over `η_k` in
(4.181)). Let `ζ : Option ι × κ → Ω → γ` have the column `k₀` constant equal to `c` and the other
entries independent with law `ν`. If `G a e` does not depend on the entry `e k₀`, then the
expectation of `G` at the cavity array `(ζ (some i, k))_{i,k}` and the last row `(ζ (none, k))_k`
equals the expectation over the cavity array of the average of `G` over `e ∼ ν^{⊗κ}`. -/
theorem integral_comp_cavity_row_eq [Finite ι] [Fintype κ] [DecidableEq κ] [Finite γ]
    [MeasurableSingletonClass γ] [IsProbabilityMeasure P] (k₀ : κ) {c : γ} {ν : Measure γ}
    [IsProbabilityMeasure ν]
    {ζ : Option ι × κ → Ω → γ} (hpiv : ∀ i ω, ζ (i, k₀) ω = c)
    (hind : iIndepFun (fun q : {p : Option ι × κ // p.2 ≠ k₀} => ζ q.val) P)
    (hlaw : ∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) ν P)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : (ι × κ → γ) → (κ → γ) → E)
    (hG : ∀ a e, G a (Function.update e k₀ c) = G a e) :
    ∫ ω, G (fun q => ζ (some q.1, q.2) ω) (fun k => ζ (none, k) ω) ∂P =
      ∫ ω, ∫ e, G (fun q => ζ (some q.1, q.2) ω) e ∂(Measure.pi fun _ : κ => ν) ∂P := by
  have := Fintype.ofFinite ι
  let S : Finset {p : Option ι × κ // p.2 ≠ k₀} := Finset.univ.filter fun q => q.val.1.isSome
  let T : Finset {p : Option ι × κ // p.2 ≠ k₀} := Finset.univ.filter fun q => q.val.1 = none
  have hST : Disjoint S T := by
    rw [Finset.disjoint_filter]
    intro q _ h1 h2
    simp [h2] at h1
  have hXY := hind.indepFun_finset₀ S T hST fun q => (hlaw q).aemeasurable
  -- the cavity array and the row as functions of the two blocks
  let φ : (S → γ) → (ι × κ → γ) := fun b p =>
    if h : p.2 = k₀ then c else b ⟨⟨(some p.1, p.2), h⟩, by simp [S]⟩
  let ψ : (T → γ) → (κ → γ) := fun b k =>
    if h : k = k₀ then c else b ⟨⟨(none, k), h⟩, by simp [T]⟩
  have hX : (fun ω (q : ι × κ) => ζ (some q.1, q.2) ω) = fun ω => φ fun i : S => ζ i.val.val ω := by
    funext ω ⟨i, k⟩
    by_cases h : k = k₀
    · subst h; simp [φ, hpiv]
    · simp [φ, h]
  have hY : (fun ω k => ζ (none, k) ω) = fun ω => ψ fun j : T => ζ j.val.val ω := by
    funext ω k
    by_cases h : k = k₀
    · subst h; simp [ψ, hpiv]
    · simp [ψ, h]
  have hSm : AEMeasurable (fun ω (i : S) => ζ i.val.val ω) P :=
    aemeasurable_pi_iff.2 fun i => (hlaw i.val).aemeasurable
  have hTm : AEMeasurable (fun ω (j : T) => ζ j.val.val ω) P :=
    aemeasurable_pi_iff.2 fun j => (hlaw j.val).aemeasurable
  have hXm : AEMeasurable (fun ω (q : ι × κ) => ζ (some q.1, q.2) ω) P := by
    rw [hX]; exact (Measurable.of_discrete (f := φ)).comp_aemeasurable hSm
  have hYm : AEMeasurable (fun ω k => ζ (none, k) ω) P := by
    rw [hY]; exact (Measurable.of_discrete (f := ψ)).comp_aemeasurable hTm
  have hind' :
      IndepFun (fun ω (q : ι × κ) => ζ (some q.1, q.2) ω) (fun ω k => ζ (none, k) ω) P := by
    rw [hX, hY]
    exact hXY.comp (Measurable.of_discrete (f := φ)) (Measurable.of_discrete (f := ψ))
  rw [hind'.integral_comp_pair_eq_integral_integral_map hXm hYm
    StronglyMeasurable.of_discrete.aestronglyMeasurable
    ((Integrable.of_finite (μ := P.map fun ω => ((fun q : ι × κ => ζ (some q.1, q.2) ω),
      fun k => ζ (none, k) ω)) (f := Function.uncurry G)).comp_aemeasurable (hXm.prodMk hYm))]
  -- the law of the row, restricted to the pivot-free coordinates, is a marginal of `ν^{⊗κ}`
  have hρ : Function.Injective fun j : T => j.val.val.2 := fun j₁ j₂ hk => by
    have h₁ : j₁.val.val.1 = none := (Finset.mem_filter.1 j₁.property).2
    have h₂ : j₂.val.val.1 = none := (Finset.mem_filter.1 j₂.property).2
    exact Subtype.ext (Subtype.ext (Prod.ext (h₁.trans h₂.symm) hk))
  have hTlaw : HasLaw (fun ω (j : T) => ζ j.val.val ω) (Measure.pi fun _ : T => ν) P :=
    (hind.precomp Subtype.val_injective).hasLaw_pi fun j => hlaw j.val
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  set a := fun q : ι × κ => ζ (some q.1, q.2) ω
  have hY' : ∀ x, G a (fun k => ζ (none, k) x) = G a (ψ fun j : T => ζ j.val.val x) := fun x => by
    rw [← congrFun hY x]
  rw [integral_map hYm StronglyMeasurable.of_discrete.aestronglyMeasurable,
    integral_congr_ae (ae_of_all _ hY')]
  have h1 := hTlaw.integral_comp (f := fun b => G a (ψ b))
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  have h2 := integral_pi_comp_injective ν hρ (fun b => G a (ψ b))
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  have hψ : ∀ e : κ → γ, ψ (fun j : T => e j.val.val.2) = Function.update e k₀ c := fun e => by
    funext k
    by_cases h : k = k₀
    · subst h; simp [ψ]
    · simp [ψ, h]
  simp only [Function.comp_def] at h1
  rw [h1, ← h2]
  simp only [hψ, hG]

end SpinGlasses

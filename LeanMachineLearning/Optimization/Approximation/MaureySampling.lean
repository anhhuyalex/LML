/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import TauCeti.Analysis.Convex.Maurey
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Maurey's sampling lemma in a Hilbert space

Let `V` be a square integrable random variable with values in a real Hilbert space, let
`X = 𝔼 V`, and let `V₁, …, V_k` be independent with the law of `V`. Then

  `𝔼 ‖X - (1/k) ∑ᵢ Vᵢ‖² ≤ 𝔼 ‖V‖² / k`,

and therefore some sample point gives deterministic `u₁, …, u_k` with the same bound. This is
Lemma 3.1 of Telgarsky's notes, attributed there to Maurey through Pisier (1980).

## Main results

* `maureySampling`: the bound for the expectation.
* `maureySamplingExistence_of_iid`: the existence of good `u₁, …, u_k` in `S` for the *Bochner mean*
  `X = 𝔼 V` of an `S`-valued random variable, which need not lie in `convexHull ℝ S`.
* `maureySamplingExistence_iSup`: the existence for a point `X` of `convexHull ℝ S`, with the
  constant `⨆ u ∈ S, ‖u‖ ^ 2` of the notes.

## Implementation notes

For `X ∈ convexHull ℝ S` no measure theory is needed, and Tau Ceti has the lemma with the better
constant `b ^ 2 - ‖X‖ ^ 2`, where `b` bounds the norm on `S`: `TauCeti.maurey_convexHull`. Use it
if a bound `b` is at hand. The version with `⨆` below needs the hypothesis `BddAbove`, because the
supremum of an unbounded set of real numbers is the junk value `0`.

The bound with the constant `b ^ 2` itself is false for points of `closure (convexHull ℝ S)`. In
`ℓ²` with the orthonormal basis `(eₙ)` put `vₙ := (1/n) • e₀ + √(1 - 1/n²) • eₙ` for `n ≥ 1` and
`S := {vₙ}`. All `‖vₙ‖ = 1`. The averages `m⁻¹ ∑_{n ≤ m} vₙ` have the squared norm
`m⁻²(m + O(log² m)) → 0`, so `0 ∈ closure (convexHull ℝ S)`. But `⟪vₙ, vₘ⟫ ≥ 1/(nm) > 0` for all
`n, m`, so for `k = 2` every choice gives `‖2⁻¹(vₙ + vₘ)‖² ≥ 1/2 + 1/(2nm) > 1/2`. What is true for
the closure is the bound with any larger constant, `TauCeti.maurey_closure_convexHull`, and the
bound of `maureySamplingExistence_of_iid` if `X` is the mean of a random variable in `S`.

## References

* M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27, Section 3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Approximation.Sampling

/-! ### Maurey's lemma in Hilbert spaces (Lemma 3.1) -/

/-- **Lemma 3.1** (Maurey; Pisier 1980), first display. In a Hilbert space `H` let `V` be a square
integrable random vector and let `V₁, …, V_k` be independent with the law of `V`. Then

  `𝔼 ‖𝔼 V - (1/k) ∑ᵢ Vᵢ‖² ≤ 𝔼 ‖V‖² / k`.

**Proof.** The cross terms in the expansion of `‖(1/k) ∑ᵢ (Vᵢ - 𝔼 V)‖²` have mean zero, so the left
side is `𝔼 ‖V - 𝔼 V‖² / k`. This is `TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le`. The
mean minimizes `c ↦ 𝔼 ‖V - c‖²`, which gives `𝔼 ‖V - 𝔼 V‖² ≤ 𝔼 ‖V‖²`. -/
theorem maureySampling
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob]
    {V : Ω → H}
    (hV_L2 : MemLp V 2 μ_prob)
    {k : ℕ} (hk : 0 < k)
    {Vᵢ : Fin k → Ω → H}
    (hVi_L2 : ∀ i, MemLp (Vᵢ i) 2 μ_prob)
    (hVi_indep : iIndepFun (m := fun _ => inferInstance) Vᵢ μ_prob)
    (hVi_map : ∀ i, Measure.map (Vᵢ i) μ_prob = Measure.map V μ_prob) :
    ∫ ω, ‖(∫ ω, V ω ∂μ_prob) - (1 / k : ℝ) • ∑ i, Vᵢ i ω‖ ^ 2 ∂μ_prob ≤
      (∫ ω, ‖V ω‖ ^ 2 ∂μ_prob) / k := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ ω, V ω ∂μ_prob := ⟨_, rfl⟩
  have hident (i : Fin k) : IdentDistrib (Vᵢ i) V μ_prob μ_prob :=
    ⟨(hVi_L2 i).aestronglyMeasurable.aemeasurable, hV_L2.aestronglyMeasurable.aemeasurable,
      hVi_map i⟩
  -- the mean minimizes the mean squared distance
  have hV : ∫ ω, ‖V ω - X‖ ^ 2 ∂μ_prob ≤ ∫ ω, ‖V ω‖ ^ 2 ∂μ_prob := by
    simpa [average_eq_integral, hX] using
      TauCeti.setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq (s := Set.univ) (c := 0)
        (measure_ne_top μ_prob _) (hV_L2.integrable one_le_two).integrableOn
        (by simpa using hV_L2.integrable_norm_pow two_ne_zero)
  have h := TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le hVi_L2
    (fun i => (hident i).integral_eq.trans hX.symm) (fun _ _ hij => hVi_indep.indepFun hij)
    fun i => (((hident i).comp (u := fun v => ‖v - X‖ ^ 2) (by fun_prop)).integral_eq).trans_le hV
  simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, ← one_div, ← hX,
    norm_sub_rev X] using h

/-! ### The deterministic (existence) form of Maurey's lemma -/

section MaureyExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]


omit [InnerProductSpace ℝ H] in
/-- `‖u‖ ^ 2 ≤ ⨆ v ∈ S, ‖v‖ ^ 2` for `u ∈ S`, provided the squared norms on `S` are bounded above.

The `BddAbove` hypothesis is genuinely needed: `Real.sSup` of a set unbounded above is the junk
value `0`. -/
theorem norm_sq_le_biSup {S : Set H} (hbdd : BddAbove ((fun u => ‖u‖ ^ 2) '' S))
    {u : H} (hu : u ∈ S) : ‖u‖ ^ 2 ≤ ⨆ v ∈ S, ‖v‖ ^ 2 := by
  obtain ⟨b, hb⟩ := hbdd
  have hbdd' : BddAbove (Set.range fun v : H => ⨆ _ : v ∈ S, ‖v‖ ^ 2) := by
    refine ⟨max b 0, ?_⟩
    rintro x ⟨v, rfl⟩
    dsimp only
    by_cases hv : v ∈ S
    · rw [ciSup_pos (f := fun _ : v ∈ S => ‖v‖ ^ 2) hv]
      exact le_max_of_le_left (hb ⟨v, hv, rfl⟩)
    · have : IsEmpty (v ∈ S) := ⟨hv⟩
      rw [Real.iSup_of_isEmpty (f := fun _ : v ∈ S => ‖v‖ ^ 2)]
      exact le_max_right _ _
  calc ‖u‖ ^ 2 = ⨆ _ : u ∈ S, ‖u‖ ^ 2 := (ciSup_pos (f := fun _ : u ∈ S => ‖u‖ ^ 2) hu).symm
    _ ≤ ⨆ v, ⨆ _ : v ∈ S, ‖v‖ ^ 2 := le_ciSup hbdd' u

/-- **Lemma 3.1, existence form, with the supremum spelled out** — the literal statement of the
"moreover" clause of Lemma 3.1 in Telgarsky's notes, for `X ∈ convexHull ℝ S`. -/
theorem maureySamplingExistence_iSup {S : Set H} {X : H} (hX : X ∈ convexHull ℝ S)
    (hbdd : BddAbove ((fun u => ‖u‖ ^ 2) '' S)) {k : ℕ} (hk : 0 < k) :
    ∃ u : Fin k → H, (∀ i, u i ∈ S) ∧
      ‖X - (1 / k : ℝ) • ∑ i, u i‖ ^ 2 ≤ (⨆ u ∈ S, ‖u‖ ^ 2) / k := by
  have ⟨v, hv⟩ := convexHull_nonempty_iff.1 ⟨X, hX⟩
  have h0 := (sq_nonneg _).trans (norm_sq_le_biSup hbdd hv)
  have ⟨u, hu, h⟩ := TauCeti.maurey_convexHull
    (fun _ hw => le_sqrt_of_sq_le (norm_sq_le_biSup hbdd hw)) hX hk
  rw [sq_sqrt h0, ← one_div] at h
  exact ⟨u, hu, h.trans (by gcongr; exact sub_le_self _ (sq_nonneg _))⟩

/-- **Lemma 3.1, existence form, for a Bochner mean.**
This is the form used by Barron's theorem: `X = 𝔼 V` where `V` is an `S`-valued random variable
whose law need not be finitely supported (so `X` need not lie in `convexHull ℝ S`, only in its
closure).  Here the probabilistic method really is needed, and it is exactly
`MeasureTheory.exists_le_integral`: an integrable function is `≤` its own mean somewhere.

**Proof.**  `maureySampling` bounds `𝔼‖X - k⁻¹ ∑ᵢ Vᵢ‖²` by `𝔼‖V‖² / k`.  The integrand is
integrable (it is `‖F‖²` for `F ∈ L²`), so some sample point `ω₀` realises a value at most the
mean; take `uᵢ := Vᵢ(ω₀)`, which lies in `S` by `hVi_mem`. -/
theorem maureySamplingExistence_of_iid
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob]
    {S : Set H} {V : Ω → H} (hV_L2 : MemLp V 2 μ_prob)
    {k : ℕ} (hk : 0 < k)
    {Vᵢ : Fin k → Ω → H}
    (hVi_mem : ∀ i ω, Vᵢ i ω ∈ S)
    (hVi_L2 : ∀ i, MemLp (Vᵢ i) 2 μ_prob)
    (hVi_indep : iIndepFun (m := fun _ => inferInstance) Vᵢ μ_prob)
    (hVi_map : ∀ i, Measure.map (Vᵢ i) μ_prob = Measure.map V μ_prob) :
    ∃ u : Fin k → H, (∀ i, u i ∈ S) ∧
      ‖(∫ ω, V ω ∂μ_prob) - (1 / k : ℝ) • ∑ i, u i‖ ^ 2 ≤ (∫ ω, ‖V ω‖ ^ 2 ∂μ_prob) / k := by
  set X : H := ∫ ω, V ω ∂μ_prob with hXdef
  -- The error process `ω ↦ X - k⁻¹ ∑ᵢ Vᵢ ω` lies in `L²`, hence its squared norm is integrable.
  have hF_L2 : MemLp (fun ω => X - (1 / k : ℝ) • ∑ i, Vᵢ i ω) 2 μ_prob := by
    have hsum : MemLp (fun ω => ∑ i, Vᵢ i ω) 2 μ_prob := by
      have hfun : (fun ω => ∑ i, Vᵢ i ω) = ∑ i, Vᵢ i := by ext ω; simp
      rw [hfun]
      exact memLp_finsetSum' Finset.univ fun i _ => hVi_L2 i
    exact (MeasureTheory.memLp_const X).sub (hsum.const_smul _)
  have hint : Integrable (fun ω => ‖X - (1 / k : ℝ) • ∑ i, Vᵢ i ω‖ ^ 2) μ_prob :=
    (memLp_two_iff_integrable_sq_norm hF_L2.aestronglyMeasurable).mp hF_L2
  obtain ⟨ω₀, hω₀⟩ := MeasureTheory.exists_le_integral hint
  exact ⟨fun i => Vᵢ i ω₀, fun i => hVi_mem i ω₀,
    hω₀.trans (maureySampling hV_L2 hk hVi_L2 hVi_indep hVi_map)⟩

end MaureyExistence

end Approximation.Sampling

end

/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Approximation.MaureySamplingL2
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Sampling from a signed measure

Let `g(x) = ∫ g(x; w) dμ(w)` for a signed measure `μ`. The measure is normalized to a probability
measure on pairs `(w, s)` of a parameter and a sign, and Maurey's lemma in `L₂(P)` gives `k`
parameters and signs with

  `‖g - (1/k) ∑ᵢ sᵢ ‖μ‖₁ g(·; wᵢ)‖² ≤ ‖μ‖₁² · sup_w ‖g(·; w)‖² / k`.

## Main results

* `maureySamplingSignedMeasure`: Lemma 3.2 of Telgarsky's notes.
* `exists_signs_integral_sq_le`: the same for the difference of two finite measures, with signs
  `±1` and a prescribed upper bound for the total mass.
* `measureReal_withDensity_ofReal_add_neg`, `integral_withDensity_ofReal_sub_neg`: the total mass of
  the signed measure `f dμ` and the integral against it, with the positive and negative part of `f`.

## References

* M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27, Section 3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Approximation.Sampling

/-! ### Maurey for signed measures (Lemma 3.2)

Following the notes, a *signed sample* is a pair `(w, s)` consisting of a parameter `w` and a
sign `s ∈ {±1}`, drawn from the normalized measure `μ_tilde` built out of the Jordan decomposition
`μ = μ₊ - μ₋`:

  `Pr[s = +1] = ‖μ₊‖₁ / ‖μ‖₁`, then `w ∼ μ_s / ‖μ_s‖₁`, and output
  `g_tilde(·; w, s) = s ‖μ‖₁ g(·; w)`.

**Refactor note.**  The signed sample used to be a bespoke `structure SignedSample (p : ℕ)` with
`weight : Fin p → ℝ`.  It is replaced here by the plain product `W × Bool` over an *abstract*
measurable parameter space `W`, for three reasons.
* A bespoke structure carries no `MeasurableSpace` instance, so it cannot be the codomain of a
  `Measure.map` — and the whole construction of `μ_tilde` is a pushforward.  (This is also the trap
  recorded in `docs/lessons_learned.md` §12, "Set Mapping with Custom Structures".)
* `W × Bool` gets `MeasurableSpace`, `BorelSpace`, … for free by instance inference.
* Abstracting `Fin p → ℝ` to `W` costs nothing and matches the notes, which remark that the
  parameter space is `ℝᵖ` only "since we might bake in biases and other feature mappings".
-/

section SignedMaurey

open MeasureTheory.SignedMeasure

variable {W : Type*} [MeasurableSpace W]

/-- The `±1` value attached to the `Bool` half of a signed sample: `true ↦ 1`, `false ↦ -1`. -/
def signWeight (s : Bool) : ℝ := if s then 1 else -1

@[simp] lemma signWeight_true : signWeight true = 1 := rfl

@[simp] lemma signWeight_false : signWeight false = -1 := rfl

@[simp] lemma signWeight_sq (s : Bool) : signWeight s ^ 2 = 1 := by
  cases s <;> norm_num [signWeight]

lemma measurable_signWeight : Measurable signWeight := measurable_of_countable _

/-- The total mass `‖μ‖₁ = ‖μ₊‖₁ + ‖μ₋‖₁` of a signed measure, as a real number.

This is `μ.totalVariation Set.univ`, pushed to `ℝ`; `SignedMeasure.totalVariation` is by
definition `μ₊ + μ₋`, so this agrees with the notes' `‖μ‖₁`. -/
noncomputable def totalMass (μ : SignedMeasure W) : ℝ := (μ.totalVariation Set.univ).toReal

/-- `‖μ‖₁ = ‖μ₊‖₁ + ‖μ₋‖₁`: the notes' formula for the total mass. -/
lemma totalMass_eq_add (μ : SignedMeasure W) :
    totalMass μ = (μ.toJordanDecomposition.posPart Set.univ).toReal
      + (μ.toJordanDecomposition.negPart Set.univ).toReal := by
  have h := μ.toJordanDecomposition.posPart_finite
  have h' := μ.toJordanDecomposition.negPart_finite
  rw [totalMass, SignedMeasure.totalVariation, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

lemma totalMass_nonneg (μ : SignedMeasure W) : 0 ≤ totalMass μ := ENNReal.toReal_nonneg

/-- A nonzero signed measure has strictly positive total mass.

Proof: if `‖μ‖₁ = 0`, then by monotonicity `μ.totalVariation i = 0` for *every* measurable `i`,
so `μ i = 0` by `SignedMeasure.null_of_totalVariation_zero`, so `μ = 0`. -/
lemma totalMass_pos {μ : SignedMeasure W} (hμ : μ ≠ 0) : 0 < totalMass μ := by
  have := μ.toJordanDecomposition.posPart_finite
  have := μ.toJordanDecomposition.negPart_finite
  have hfin : μ.totalVariation Set.univ ≠ ⊤ := by
    rw [SignedMeasure.totalVariation]
    exact measure_ne_top _ _
  rw [totalMass, ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.mpr ?_, lt_top_iff_ne_top.mpr hfin⟩
  intro h
  refine hμ (MeasureTheory.VectorMeasure.ext fun i hi => ?_)
  have hle : μ.totalVariation i ≤ μ.totalVariation Set.univ := measure_mono (Set.subset_univ i)
  have hzero : μ.totalVariation i = 0 := le_antisymm (h ▸ hle) zero_le
  simpa using SignedMeasure.null_of_totalVariation_zero μ hzero

/-- The normalized sampling distribution `μ_tilde` on signed samples `W × Bool`, obtained by pushing
`μ₊` forward along `w ↦ (w, true)`, `μ₋` forward along `w ↦ (w, false)`, and normalizing by the
total mass.

Marginalizing out the sign recovers `Pr[s = +1] = ‖μ₊‖₁ / ‖μ‖₁` and, conditionally on the sign,
`w ∼ μ_s / ‖μ_s‖₁`, exactly as in the notes. -/
noncomputable def jordanSample (μ : SignedMeasure W) : Measure (W × Bool) :=
  (μ.totalVariation Set.univ)⁻¹ •
    (μ.toJordanDecomposition.posPart.map (fun w => (w, true))
      + μ.toJordanDecomposition.negPart.map (fun w => (w, false)))

/-- `μ_tilde` is a probability measure (for `μ ≠ 0`).

Informal proof: the two pushforwards have total masses `‖μ₊‖₁` and `‖μ₋‖₁` (pushforward along a
measurable map preserves the mass of the whole space), so the unnormalized measure has mass
`‖μ‖₁ = μ.totalVariation univ`, which is nonzero (`totalMass_pos`) and finite; scaling by its
inverse gives mass `1`. -/
instance isProbabilityMeasure_jordanSample {μ : SignedMeasure W} [NeZero μ] :
    IsProbabilityMeasure (jordanSample μ) := by
  constructor
  have := μ.toJordanDecomposition.posPart_finite
  have := μ.toJordanDecomposition.negPart_finite
  have h_meas_true : Measurable (fun w : W => (w, true)) :=
    Measurable.prodMk measurable_id measurable_const
  have h_meas_false : Measurable (fun w : W => (w, false)) :=
    Measurable.prodMk measurable_id measurable_const
  have h_pos := μ.toJordanDecomposition.posPart.map_apply h_meas_true
    (MeasurableSet.univ : MeasurableSet Set.univ)
  have h_neg := μ.toJordanDecomposition.negPart.map_apply h_meas_false
    (MeasurableSet.univ : MeasurableSet Set.univ)
  dsimp [jordanSample]
  simp only [smul_apply, add_apply, smul_eq_mul]
  rw [h_pos, h_neg]
  simp only [Set.preimage_univ]
  change (μ.totalVariation Set.univ)⁻¹ * (μ.totalVariation Set.univ) = 1
  rw [ENNReal.inv_mul_cancel]
  · intro h_zero
    have hne : μ ≠ 0 := NeZero.ne μ
    have hpos : 0 < (μ.totalVariation Set.univ).toReal := totalMass_pos hne
    revert hpos
    rw [h_zero]
    simp
  · change μ.toJordanDecomposition.posPart Set.univ + μ.toJordanDecomposition.negPart Set.univ ≠ ⊤
    have h1 := measure_ne_top μ.toJordanDecomposition.posPart Set.univ
    have h2 := measure_ne_top μ.toJordanDecomposition.negPart Set.univ
    exact ENNReal.add_ne_top.mpr ⟨h1, h2⟩

/-- The `μ_tilde`-integral splits over the two parts of the Jordan decomposition:

  `∫ f dμ_tilde = ‖μ‖₁⁻¹ ( ∫ f(w, +1) dμ₊(w) + ∫ f(w, -1) dμ₋(w) )`.

Informal proof: `MeasureTheory.integral_smul_measure` peels off the scalar,
`MeasureTheory.integral_add_measure` splits the sum, and `MeasureTheory.integral_map` (with the
measurable embeddings `w ↦ (w, true)` and `w ↦ (w, false)`) rewrites each pushforward integral.
Note `ENNReal.toReal_inv` is needed to turn the `ℝ≥0∞` scalar into `(totalMass μ)⁻¹`. -/
lemma integral_jordanSample {μ : SignedMeasure W} (f : W × Bool → ℝ)
    (hf_pos : Integrable (fun w => f (w, true)) μ.toJordanDecomposition.posPart)
    (hf_neg : Integrable (fun w => f (w, false)) μ.toJordanDecomposition.negPart) :
    ∫ z, f z ∂(jordanSample μ)
      = (totalMass μ)⁻¹ * ((∫ w, f (w, true) ∂μ.toJordanDecomposition.posPart)
          + ∫ w, f (w, false) ∂μ.toJordanDecomposition.negPart) := by
  dsimp [jordanSample]
  rw [MeasureTheory.integral_smul_measure]
  rw [MeasureTheory.integral_add_measure]
  · congr 1
    · exact ENNReal.toReal_inv (μ.totalVariation Set.univ)
    · congr 1
      · exact (measurableEmbedding_prod_mk_right true).integral_map f
      · exact (measurableEmbedding_prod_mk_right false).integral_map f
  · exact ((measurableEmbedding_prod_mk_right true).integrable_map_iff).mpr hf_pos
  · exact ((measurableEmbedding_prod_mk_right false).integrable_map_iff).mpr hf_neg

/-- The integral of `g` against a *signed* measure, defined through the Jordan decomposition:
`∫ g dμ := ∫ g dμ₊ - ∫ g dμ₋`.

Mathlib has no Bochner integral against a `SignedMeasure` (only `VectorMeasure.withDensityᵥ`),
so we introduce it here.  Everything downstream is stated in terms of this. -/
noncomputable def signedIntegral (μ : SignedMeasure W) (g : W → ℝ) : ℝ :=
  (∫ w, g w ∂μ.toJordanDecomposition.posPart) - ∫ w, g w ∂μ.toJordanDecomposition.negPart

/-- The rescaled atom `g_tilde(·; w, s) = s · ‖μ‖₁ · g(w)` attached to a signed sample `z = (w, s)`.
This is the random element of `L₂(P)` that Maurey's lemma is applied to. -/
noncomputable def rescaled (μ : SignedMeasure W) (g : W → ℝ) (z : W × Bool) : ℝ :=
  signWeight z.2 * totalMass μ * g z.1

/-- **"This sampling procedure has the correct mean"** (the display just before Lemma 3.2).

  `𝔼_{(w,s) ∼ μ_tilde} [ s ‖μ‖₁ g(w) ] = ∫ g dμ₊ - ∫ g dμ₋ = ∫ g dμ`.

Informal proof.  By `integral_jordanSample` applied to `f = rescaled μ g`,

  `𝔼 g_tilde = ‖μ‖₁⁻¹ ( ∫ (+1)·‖μ‖₁·g dμ₊ + ∫ (-1)·‖μ‖₁·g dμ₋ )`
       `= ‖μ‖₁⁻¹ · ‖μ‖₁ · ( ∫ g dμ₊ - ∫ g dμ₋ )`
       `= signedIntegral μ g`,

using `integral_const_mul` on each piece and `‖μ‖₁ ≠ 0` (`totalMass_pos`) to cancel.
This is the *only* place the specific normalization of `μ_tilde` is used. -/
lemma integral_rescaled {μ : SignedMeasure W} (hμ : μ ≠ 0) (g : W → ℝ)
    (hg_pos : Integrable g μ.toJordanDecomposition.posPart)
    (hg_neg : Integrable g μ.toJordanDecomposition.negPart) :
    ∫ z, rescaled μ g z ∂(jordanSample μ) = signedIntegral μ g := by
  have Hpos : Integrable (fun w => rescaled μ g (w, true)) μ.toJordanDecomposition.posPart := by
    simp_rw [rescaled, signWeight_true, one_mul]
    exact hg_pos.const_mul (totalMass μ)
  have Hneg : Integrable (fun w => rescaled μ g (w, false)) μ.toJordanDecomposition.negPart := by
    simp_rw [rescaled, signWeight_false, neg_mul, one_mul]
    exact (hg_neg.const_mul (totalMass μ)).neg
  rw [integral_jordanSample (rescaled μ g) Hpos Hneg]
  simp_rw [rescaled, signWeight_true, signWeight_false, one_mul, neg_one_mul, neg_mul]
  rw [MeasureTheory.integral_neg]
  simp_rw [← smul_eq_mul]
  rw [MeasureTheory.integral_smul, MeasureTheory.integral_smul]
  simp_rw [smul_eq_mul]
  rw [← sub_eq_add_neg, ← mul_sub, ← mul_assoc]
  have Hmass : totalMass μ ≠ 0 := (totalMass_pos hμ).ne'
  rw [inv_mul_cancel₀ Hmass, one_mul]
  rfl

/-- The second moment of an atom is `‖μ‖₁²` times that of `g(w)`:
`(g_tilde(x; w, s))² = ‖μ‖₁² · g(w)(x)²`, since `s² = 1`. -/
lemma rescaled_sq (μ : SignedMeasure W) (g : W → ℝ) (z : W × Bool) :
    rescaled μ g z ^ 2 = totalMass μ ^ 2 * g z.1 ^ 2 := by
  simp only [rescaled, mul_pow, signWeight_sq]
  ring

/-- **Lemma 3.2** (Maurey for signed measures; Telgarsky 2021).
Let μ be a nonzero signed measure on S ⊆ ℝᵖ and write
  g(x) := ∫ g(x;w) dμ(w).
Let P be a probability measure on x and (w_tilde₁, …, w_tildeₖ) be iid draws from the
normalized distribution derived from the Jordan decomposition of μ. Then

  𝔼[‖g - (1/k) ∑ᵢ g_tilde(·; w_tildeᵢ)‖²_{L₂(P)}] ≤ ‖μ‖₁² · sup_{w ∈ S} ‖g(·;w)‖²_{L₂(P)} / k.

**Proof sketch.** The Jordan decomposition gives μ = μ₊ - μ₋. We define a probability
distribution on pairs (s, w) with s ∈ {±1} by:
  P[s = +1] = ‖μ₊‖₁ / ‖μ‖₁, then sample w ~ μ_s/‖μ_s‖₁.
Then g_tilde(x;(s,w)) = s‖μ‖₁g(x;w) has the correct mean 𝔼[g_tilde(x;(s,w))] = g(x),
and ‖g_tilde‖²_{L₂(P)} ≤ ‖μ‖₁² sup_w ‖g(·;w)‖²_{L₂(P)}.
Apply the standard Maurey lemma to the Hilbert space L₂(P). -/
theorem maureySamplingSignedMeasure
    {Ω_x : Type*} {mΩ_x : MeasurableSpace Ω_x}
    (P : Measure Ω_x) [IsFiniteMeasure P]
    {μ : SignedMeasure W} (hμ : μ ≠ 0)
    {S : Set W} (hS : MeasurableSet S) (hS_supp : μ.totalVariation Sᶜ = 0)
    (g : W → Ω_x → ℝ)
    (hg_meas : Measurable (Function.uncurry g))
    (hg_L2 : ∀ w, MemLp (g w) 2 P)
    (hg_int_pos : ∀ x, Integrable (fun w => g w x) μ.toJordanDecomposition.posPart)
    (hg_int_neg : ∀ x, Integrable (fun w => g w x) μ.toJordanDecomposition.negPart)
    {B : ℝ} (hB : ∀ w ∈ S, ∫ x, g w x ^ 2 ∂P ≤ B)
    {k : ℕ} (hk : 0 < k) :
    ∃ ws : Fin k → W × Bool, (∀ i, (ws i).1 ∈ S) ∧
      ∫ x, (signedIntegral μ (fun w => g w x)
              - (1 / k : ℝ) * ∑ i, rescaled μ (fun w => g w x) (ws i)) ^ 2 ∂P
        ≤ totalMass μ ^ 2 * B / k := by
  /-
  Lean plan (all the mathematical content is already isolated in the lemmas above):

  1. `haveI : NeZero μ := ⟨hμ⟩`, so `jordanSample μ` is a probability measure.
  2. Apply `exists_le_integral_sq_of_mean` with
       `ν := jordanSample μ`,
       `F := fun z x => rescaled μ (fun w => g w x) z`,
       `f := fun x => signedIntegral μ (fun w => g w x)`,
       `C := totalMass μ ^ 2 * B`,
       `N := (fun z => z.1) ⁻¹' Sᶜ`   (the samples landing outside `S`).
  3. Discharge its hypotheses:
     * `hmean` is `integral_rescaled hμ (fun w => g w x) (hg_int_pos x) (hg_int_neg x)`,
       applied for *every* `x` (so the `∀ᵐ` is trivial).
     * `hC`: for `ν`-a.e. `z = (w, s)` we have `w ∈ S` (that is exactly `hν_N` below), and then
         `∫ x, F z x ^ 2 ∂P = totalMass μ ^ 2 * ∫ x, g w x ^ 2 ∂P ≤ totalMass μ ^ 2 * B`
       by `rescaled_sq`, `integral_const_mul`, `hB`, and `sq_nonneg (totalMass μ)`.
     * `hν_N : jordanSample μ N = 0`.  Unfolding `jordanSample`, `N` pulls back to `Sᶜ` under
       both pushforwards, and `μ.totalVariation Sᶜ = 0` says exactly that `μ₊ Sᶜ = μ₋ Sᶜ = 0`
       (`SignedMeasure.totalVariation` is `μ₊ + μ₋`, and a sum of measures vanishes on a set iff
       both do).  Scaling by `‖μ‖₁⁻¹` preserves nullity.
  4. The returned `ws : Fin k → W × Bool` avoids `N`, i.e. `(ws i).1 ∈ S`, which is the first
     conjunct; the second is the returned bound.
  -/
  have : NeZero μ := ⟨hμ⟩
  let ν := jordanSample μ
  let F : W × Bool → Ω_x → ℝ := fun z x => rescaled μ (fun w => g w x) z
  let f_mean : Ω_x → ℝ := fun x => signedIntegral μ (fun w => g w x)
  let C := totalMass μ ^ 2 * B
  let N : Set (W × Bool) := (fun z => z.1) ⁻¹' Sᶜ
  have hmean : ∀ x, ∫ w, F w x ∂ν = f_mean x := by
    intro x
    exact integral_rescaled hμ (fun w => g w x) (hg_int_pos x) (hg_int_neg x)
  have hN : ν N = 0 := by
    change (μ.totalVariation Set.univ)⁻¹ *
      ((Measure.map (fun w ↦ (w, true)) μ.toJordanDecomposition.posPart) ((fun z ↦ z.1) ⁻¹' Sᶜ) +
      (Measure.map (fun w ↦ (w, false)) μ.toJordanDecomposition.negPart) ((fun z ↦ z.1) ⁻¹' Sᶜ)) = 0
    have hN_meas : MeasurableSet ((fun z : W × Bool ↦ z.1) ⁻¹' Sᶜ) := measurable_fst hS.compl
    rw [Measure.map_apply (measurableEmbedding_prod_mk_right true).measurable hN_meas]
    rw [Measure.map_apply (measurableEmbedding_prod_mk_right false).measurable hN_meas]
    have h_pre1 : (fun (w : W) ↦ (w, true)) ⁻¹' ((fun z : W × Bool ↦ z.1) ⁻¹' Sᶜ) = Sᶜ := rfl
    have h_pre2 : (fun (w : W) ↦ (w, false)) ⁻¹' ((fun z : W × Bool ↦ z.1) ⁻¹' Sᶜ) = Sᶜ := rfl
    rw [h_pre1, h_pre2]
    have h_tot : μ.toJordanDecomposition.posPart Sᶜ + μ.toJordanDecomposition.negPart Sᶜ = 0 := by
      exact hS_supp
    rw [h_tot, mul_zero]
  have hC : ∀ᵐ z ∂ν, ∫ x, F z x ^ 2 ∂P ≤ C := by
    have H1 : ∀ z : W × Bool, z.1 ∈ S → ∫ x, F z x ^ 2 ∂P ≤ C := by
      intro z hz_S
      simp_rw [F, rescaled_sq]
      simp_rw [← smul_eq_mul, MeasureTheory.integral_smul, smul_eq_mul]
      have h_le := hB z.1 hz_S
      have h_pos : 0 ≤ totalMass μ ^ 2 := sq_nonneg (totalMass μ)
      exact mul_le_mul_of_nonneg_left h_le h_pos
    exact (MeasureTheory.ae_iff.mpr hN).mono H1
  have hF_meas : Measurable (Function.uncurry F) := by
    dsimp [Function.uncurry, F, rescaled]
    have H1 : Measurable (fun p : (W × Bool) × Ω_x => signWeight p.1.2) :=
      measurable_signWeight.comp (measurable_snd.comp measurable_fst)
    have H2 : Measurable (fun p : (W × Bool) × Ω_x => totalMass μ) :=
      measurable_const
    have H3 : Measurable (fun p : (W × Bool) × Ω_x => g p.1.1 p.2) :=
      hg_meas.comp (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd)
    exact (H1.mul H2).mul H3
  have hF_L2 : ∀ z, MemLp (F z) 2 P := by
    intro z
    dsimp [F, rescaled]
    have H := hg_L2 z.1
    exact MemLp.const_mul H (signWeight z.2 * totalMass μ)
  rcases exists_le_integral_sq_of_mean ν P F f_mean hF_meas hF_L2
    hmean hC hN hk with ⟨ws, hws_N, hws_bound⟩
  use ws
  constructor
  · intro i
    have h_not : ws i ∉ N := hws_N i
    by_contra h
    exact h_not h
  · exact hws_bound

end SignedMaurey

/-! ### Signs and a prescribed total mass -/

/-- The integral against the measure with density `max f 0`. -/
private theorem integral_withDensity_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) (h : X → ℝ) :
    ∫ x, h x ∂μ.withDensity (fun x => ENNReal.ofReal (f x)) = ∫ x, max (f x) 0 * h x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- The masses of the positive and the negative part of `f dμ` add up to `∫ |f| dμ`. -/
theorem measureReal_withDensity_ofReal_add_neg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) :
    (μ.withDensity fun x => ENNReal.ofReal (f x)).real Set.univ +
      (μ.withDensity fun x => ENNReal.ofReal (-f x)).real Set.univ = ∫ x, |f x| ∂μ := by
  have hr {h : X → ℝ} (hh : Integrable h μ) :
      (μ.withDensity fun x => ENNReal.ofReal (h x)).real Set.univ = ∫ x, max (h x) 0 ∂μ := by
    simpa using integral_withDensity_ofReal hh 1
  have hfn : Integrable (fun x => -f x) μ := hf.neg
  rw [hr hf, hr hfn, ← integral_add hf.pos_part hfn.pos_part]
  refine integral_congr_ae (.of_forall fun x => ?_)
  rcases le_total (f x) 0 with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]

/-- The integral of a bounded function against the signed measure `f dμ`, written with the
positive and the negative part of `f`. -/
theorem integral_withDensity_ofReal_sub_neg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f h : X → ℝ} (hf : Integrable f μ) (hh : AEStronglyMeasurable h μ) {c : ℝ}
    (hc : ∀ᵐ x ∂μ, ‖h x‖ ≤ c) :
    ∫ x, h x ∂μ.withDensity (fun x => ENNReal.ofReal (f x)) -
      ∫ x, h x ∂μ.withDensity (fun x => ENNReal.ofReal (-f x)) = ∫ x, f x * h x ∂μ := by
  have hfn : Integrable (fun x => -f x) μ := hf.neg
  rw [integral_withDensity_ofReal hf, integral_withDensity_ofReal hfn,
    ← integral_sub (hf.pos_part.mul_bdd hh hc) (hfn.pos_part.mul_bdd hh hc)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  rcases le_total (f x) 0 with h | h <;> simp [h]

/-- The case of `exists_signs_integral_sq_le` in which the two masses add up to exactly `A`. -/
private theorem exists_signs_integral_sq_le_of_eq {W : Type*} [MeasurableSpace W]
    {Ω_x : Type*} {mΩ_x : MeasurableSpace Ω_x}
    (P : Measure Ω_x) [IsFiniteMeasure P] (α β : Measure W) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {A : ℝ} (hA : 0 < A) (hαβ : α.real Set.univ + β.real Set.univ = A) (g : W → Ω_x → ℝ)
    (hg_meas : Measurable (Function.uncurry g)) (hg_L2 : ∀ w, MemLp (g w) 2 P)
    (hα : ∀ x, Integrable (fun w => g w x) α) (hβ : ∀ x, Integrable (fun w => g w x) β)
    {B : ℝ} (hB : ∀ w, ∫ x, g w x ^ 2 ∂P ≤ B) {k : ℕ} (hk : 0 < k) :
    ∃ (w : Fin k → W) (s : Fin k → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∫ x, (∫ w, g w x ∂α - ∫ w, g w x ∂β - A / k * ∑ i, s i * g (w i) x) ^ 2 ∂P ≤
        A ^ 2 * B / k := by
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (W × Bool), ν = (ENNReal.ofReal A)⁻¹ •
    (α.map (·, true) + β.map (·, false)) := ⟨_, rfl⟩
  have hmap (γ : Measure W) (s : Bool) : γ.map (·, s) Set.univ = γ Set.univ :=
    Measure.map_apply (by fun_prop) .univ
  have hmass : α Set.univ + β Set.univ = ENNReal.ofReal A := by
    rw [← hαβ, ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ofReal_measureReal,
      ofReal_measureReal]
  have hνp : IsProbabilityMeasure ν := ⟨calc
    ν Set.univ = (ENNReal.ofReal A)⁻¹ * (α Set.univ + β Set.univ) := by simp [hν, hmap, mul_add]
    _ = 1 := by
      rw [hmass, ENNReal.inv_mul_cancel (by simpa using hA) ENNReal.ofReal_ne_top]⟩
  have hmean (x : Ω_x) : ∫ z, signWeight z.2 * A * g z.1 x ∂ν =
      ∫ w, g w x ∂α - ∫ w, g w x ∂β := by
    have ht := measurableEmbedding_prod_mk_right (β := W) true
    have hf := measurableEmbedding_prod_mk_right (β := W) false
    have hsum : ∫ z, signWeight z.2 * A * g z.1 x ∂(α.map (·, true) + β.map (·, false)) =
        A * (∫ w, g w x ∂α - ∫ w, g w x ∂β) := by
      rw [integral_add_measure
        (ht.integrable_map_iff.2 (by simpa [Function.comp_def] using (hα x).const_mul (1 * A)))
        (hf.integrable_map_iff.2 (by simpa [Function.comp_def] using (hβ x).const_mul (-1 * A))),
        ht.integral_map, hf.integral_map]
      simp only [signWeight_true, signWeight_false, integral_const_mul]
      ring
    rw [hν, integral_smul_measure, hsum]
    simp [ENNReal.toReal_ofReal hA.le, hA.ne']
  have hF : Measurable (Function.uncurry fun (z : W × Bool) x => signWeight z.2 * A * g z.1 x) :=
    ((measurable_signWeight.comp (measurable_snd.comp measurable_fst)).mul_const A).mul
      (hg_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨z, -, hz⟩ := exists_le_integral_sq_of_mean ν P (fun z x => signWeight z.2 * A * g z.1 x)
    _ hF (fun z => (hg_L2 z.1).const_mul _) hmean (C := A ^ 2 * B) (.of_forall fun z => by
      simp only [mul_pow, signWeight_sq, one_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (sq_nonneg A)) (measure_empty (μ := ν)) hk
  refine ⟨fun i => (z i).1, fun i => signWeight (z i).2, fun i => ?_, le_of_eq_of_le ?_ hz⟩
  · rcases h : (z i).2 <;> simp [h]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **Maurey sampling with signs `±1` and a prescribed total mass.** Let `g x = ∫ g(x; w) dα(w) -
∫ g(x; w) dβ(w)` for finite measures `α`, `β` whose masses add up to at most `A`. Then there are
parameters `w i` and signs `s i` with
`‖g - (A / k) ∑ i, s i * g(·; w i)‖² ≤ A² B / k` in `L²(P)`, where `B` bounds `‖g(·; w)‖²`. The
missing mass is given to one parameter with both signs in equal parts, which does not change the
mean. -/
theorem exists_signs_integral_sq_le {W : Type*} [MeasurableSpace W] [Nonempty W]
    {Ω_x : Type*} {mΩ_x : MeasurableSpace Ω_x}
    (P : Measure Ω_x) [IsFiniteMeasure P] (α β : Measure W) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {A : ℝ} (hA : 0 < A) (hαβ : α.real Set.univ + β.real Set.univ ≤ A) (g : W → Ω_x → ℝ)
    (hg_meas : Measurable (Function.uncurry g)) (hg_L2 : ∀ w, MemLp (g w) 2 P)
    (hα : ∀ x, Integrable (fun w => g w x) α) (hβ : ∀ x, Integrable (fun w => g w x) β)
    {B : ℝ} (hB : ∀ w, ∫ x, g w x ^ 2 ∂P ≤ B) {k : ℕ} (hk : 0 < k) :
    ∃ (w : Fin k → W) (s : Fin k → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∫ x, (∫ w, g w x ∂α - ∫ w, g w x ∂β - A / k * ∑ i, s i * g (w i) x) ^ 2 ∂P ≤
        A ^ 2 * B / k := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  obtain ⟨r, hr⟩ : ∃ r, r = (A - (α.real Set.univ + β.real Set.univ)) / 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : Measure W, δ = ENNReal.ofReal r • Measure.dirac w₀ := ⟨_, rfl⟩
  have hδf : IsFiniteMeasure δ := hδ ▸ Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hδr : δ.real Set.univ = r := by simp [hδ, Measure.real, hr0]
  have hδi (x : Ω_x) : Integrable (fun w => g w x) δ :=
    hδ ▸ (integrable_dirac' (hg_meas.comp measurable_prodMk_right).stronglyMeasurable
      (by simp)).smul_measure ENNReal.ofReal_ne_top
  obtain ⟨w, s, hs, h⟩ := exists_signs_integral_sq_le_of_eq P (α + δ) (β + δ) hA
    (by rw [measureReal_add_apply, measureReal_add_apply, hδr]; linarith) g hg_meas hg_L2
    (fun x => (hα x).add_measure (hδi x)) (fun x => (hβ x).add_measure (hδi x)) hB hk
  refine ⟨w, s, hs, le_of_eq_of_le (integral_congr_ae (.of_forall fun x => ?_)) h⟩
  simp only [integral_add_measure (hα x) (hδi x), integral_add_measure (hβ x) (hδi x),
    add_sub_add_right_eq_sub]

end Approximation.Sampling

end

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

private lemma integral_norm_sq_eq_of_map_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Type*} [NormedAddCommGroup H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} {X Y : Ω → H}
    (hX_L2 : MemLp X 2 μ) (hY_L2 : MemLp Y 2 μ)
    (hmap : Measure.map X μ = Measure.map Y μ) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  calc
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = ∫ y, ‖y‖ ^ 2 ∂Measure.map X μ := by
      symm
      exact MeasureTheory.integral_map hX_L2.aestronglyMeasurable.aemeasurable (by fun_prop)
    _ = ∫ y, ‖y‖ ^ 2 ∂Measure.map Y μ := by rw [hmap]
    _ = ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
      exact MeasureTheory.integral_map hY_L2.aestronglyMeasurable.aemeasurable (by fun_prop)

private lemma integral_centered_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V W : Ω → H}
    (hV_L2 : MemLp V 2 μ)
    (hmean : ∫ ω, V ω ∂μ = ∫ ω, W ω ∂μ) :
    ∫ ω, (V ω - ∫ t, W t ∂μ) ∂μ = 0 := by
  have hV_int : Integrable V μ := hV_L2.integrable (by norm_num)
  have hconst_int : Integrable (fun _ : Ω => ∫ t, W t ∂μ) μ := by
    simp
  rw [MeasureTheory.integral_sub hV_int hconst_int]
  simpa [MeasureTheory.integral_const] using sub_eq_zero.mpr hmean

/-- Cross-term factorization for independent Hilbert-valued variables.

Informal proof:
1. Apply `ProbabilityTheory.IndepFun.integral_bilin` to the continuous bilinear map
   `(x, y) ↦ ⟪x, y⟫`.
2. The result is exactly
   `E[⟪X, Y⟫] = ⟪E[X], E[Y]⟫`.
3. We use this later with centered variables `X := Vᵢ - E[V]` and `Y := Vⱼ - E[V]`.

Lean plan:
* use `innerₗ H` as the bilinear map;
* discharge the integrability hypotheses from `MemLp ... 2`;
* `simpa` to rewrite the bilinear-map application as `inner`.
-/
private lemma integral_inner_eq_inner_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω}
    {X Y : Ω → H}
    (hXY : X ⟂ᵢ[μ] Y)
    (hX_int : Integrable X μ)
    (hY_int : Integrable Y μ) :
    ∫ ω, inner ℝ (X ω) (Y ω) ∂μ = inner ℝ (∫ ω, X ω ∂μ) (∫ ω, Y ω ∂μ) := by
  have h := ProbabilityTheory.IndepFun.integral_bilin hXY hX_int hY_int (innerSL ℝ)
  convert h using 1
  · apply MeasureTheory.integral_congr_ae
    exact ae_of_all μ (fun ω => innerSL_apply_apply ℝ (X ω) (Y ω))
  · exact innerSL_apply_apply ℝ (∫ ω, X ω ∂μ) (∫ ω, Y ω ∂μ)

/-- For distinct indices, the centered cross term has zero integral.

Informal proof:
1. Set `X := ∫ ω, V ω ∂μ`.
2. Replace `Vᵢ i` and `Vᵢ j` by the centered variables
   `Yᵢ := Vᵢ i - X`, `Yⱼ := Vᵢ j - X`.
3. Independence is preserved under measurable postcomposition, so `Yᵢ` and `Yⱼ`
   are still independent.
   This is where Lean needs the technical hypothesis `[MeasurableSub₂ H]`: the map
   `z ↦ z - X` must be measurable in order to apply `ProbabilityTheory.IndepFun.comp`.
4. Apply `integral_inner_eq_inner_integral` to get
   `E[⟪Yᵢ, Yⱼ⟫] = ⟪E[Yᵢ], E[Yⱼ]⟫`.
5. Each centered expectation is zero by `integral_centered_eq_zero`, hence the
   right-hand side vanishes.

This is the key step making all off-diagonal terms disappear in Maurey's lemma.
-/
private lemma integral_centered_inner_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ}
    {V : Ω → H}
    {Vᵢ : Fin k → Ω → H}
    (hVi_L2 : ∀ i, MemLp (Vᵢ i) 2 μ)
    (hVi_mean : ∀ i, ∫ ω, Vᵢ i ω ∂μ = ∫ ω, V ω ∂μ)
    (hVi_indep : iIndepFun (m := fun _ => inferInstance) Vᵢ μ)
    {i j : Fin k} (hij : i ≠ j) :
    ∫ ω, inner ℝ (Vᵢ i ω - ∫ t, V t ∂μ) (Vᵢ j ω - ∫ t, V t ∂μ) ∂μ = 0 := by
  let X := ∫ t, V t ∂μ
  let Yᵢ := Vᵢ i - fun _ : Ω => X
  let Yⱼ := Vᵢ j - fun _ : Ω => X
  have hYij_indep : Yᵢ ⟂ᵢ[μ] Yⱼ := by
    have hXi_indep : Vᵢ i ⟂ᵢ[μ] Vᵢ j := hVi_indep.indepFun hij
    have h_meas : Measurable (fun x : H => x - X) := measurable_sub_const X
    have hYi : Yᵢ = (fun x : H => x - X) ∘ Vᵢ i := by ext ω; simp [Yᵢ]
    have hYj : Yⱼ = (fun x : H => x - X) ∘ Vᵢ j := by ext ω; simp [Yⱼ]
    rw [hYi, hYj]
    exact hXi_indep.comp h_meas h_meas
  have hYᵢ_int : Integrable Yᵢ μ := by
    simpa [Yᵢ] using (hVi_L2 i).integrable (by norm_num) |>.sub (integrable_const X)
  have hYⱼ_int : Integrable Yⱼ μ := by
    simpa [Yⱼ] using (hVi_L2 j).integrable (by norm_num) |>.sub (integrable_const X)
  have h := integral_inner_eq_inner_integral hYij_indep hYᵢ_int hYⱼ_int
  have hYi_zero : ∫ ω, Yᵢ ω ∂μ = 0 := integral_centered_eq_zero (hVi_L2 i) (hVi_mean i)
  have hYj_zero : ∫ ω, Yⱼ ω ∂μ = 0 := integral_centered_eq_zero (hVi_L2 j) (hVi_mean j)
  have h_eq : ∀ ω, inner ℝ (Vᵢ i ω - X) (Vᵢ j ω - X) = inner ℝ (Yᵢ ω) (Yⱼ ω) := by
    intro ω
    simp [Yᵢ, Yⱼ]
  rw [integral_congr_ae (ae_of_all μ h_eq), h, hYi_zero, hYj_zero]
  simp

/-- Diagonal second-moment identity for centered samples.

Informal proof:
1. Expand `‖v - X‖²` using `norm_sub_sq_real`:
   `‖v‖² - 2⟪v, X⟫ + ‖X‖²`.
2. Integrate termwise.
3. Use `integral_inner` to rewrite `∫ ⟪Vᵢ, X⟫ = ⟪∫ Vᵢ, X⟫`.
4. Substitute `∫ Vᵢ = ∫ V = X`, so the middle term becomes `2‖X‖²`.
5. What remains is `E[‖Vᵢ - X‖²] = E[‖Vᵢ‖²] - ‖X‖²`.

This is the diagonal term in the Maurey expansion.
-/
private lemma integral_centered_norm_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V W : Ω → H}
    (hV_L2 : MemLp V 2 μ)
    (hmean : ∫ ω, V ω ∂μ = ∫ ω, W ω ∂μ) :
    let X := ∫ ω, W ω ∂μ
    ∫ ω, ‖V ω - X‖ ^ 2 ∂μ = ∫ ω, ‖V ω‖ ^ 2 ∂μ - ‖X‖ ^ 2 := by
  intro X
  have hV_int : Integrable V μ := hV_L2.integrable (by norm_num)
  have h1 (ω : Ω) : ‖V ω - X‖ ^ 2 = ‖V ω‖ ^ 2 - 2 * inner ℝ (V ω) X + ‖X‖ ^ 2 := by
    rw [norm_sub_sq_real (V ω) X]
  have h2 : ∫ ω, ‖V ω - X‖ ^ 2 ∂μ = ∫ ω, (‖V ω‖ ^ 2 - 2 * inner ℝ (V ω) X + ‖X‖ ^ 2) ∂μ := by
    congr 1
    ext ω
    exact h1 ω
  have h3 : Integrable (fun ω => ‖V ω‖ ^ 2) μ :=
    hV_L2.integrable_norm_pow (by norm_num)
  have h4 : Integrable (fun ω => inner ℝ (V ω) X) μ := by
    have h : Integrable ((innerSL ℝ X) ∘ V) μ :=
      ContinuousLinearMap.integrable_comp (innerSL ℝ X) hV_int
    have h_eq : (fun ω => inner ℝ (V ω) X) = (innerSL ℝ X) ∘ V := by
      ext ω
      calc inner ℝ (V ω) X
          = inner ℝ X (V ω) := (real_inner_comm (V ω) X).symm
        _ = (innerSL ℝ X) (V ω) := by rw [innerSL_apply_apply ℝ X (V ω)]
        _ = ((innerSL ℝ X) ∘ V) ω := rfl
    rwa [h_eq]
  have h5 : Integrable (fun _ : Ω => ‖X‖ ^ 2) μ := by simp
  have h6 : ∫ ω, inner ℝ (V ω) X ∂μ = inner ℝ (∫ ω, V ω ∂μ) X := by
    calc ∫ ω, inner ℝ (V ω) X ∂μ
        = ∫ ω, inner ℝ X (V ω) ∂μ := by congr 1; ext ω; exact (real_inner_comm (V ω) X).symm
      _ = inner ℝ X (∫ ω, V ω ∂μ) := integral_inner hV_int X
      _ = inner ℝ (∫ ω, V ω ∂μ) X := (real_inner_comm X (∫ ω, V ω ∂μ)).symm
  have h7 : ∫ ω, (‖V ω‖ ^ 2 - 2 * inner ℝ (V ω) X + ‖X‖ ^ 2) ∂μ
      = (∫ ω, ‖V ω‖ ^ 2 ∂μ) - 2 * (∫ ω, inner ℝ (V ω) X ∂μ) + ‖X‖ ^ 2 := by
    rw [integral_add]
    · rw [integral_sub]
      · rw [integral_const_mul]
        rw [MeasureTheory.integral_const]
        simp
      · exact h3
      · exact h4.const_mul 2
    · exact h3.sub (h4.const_mul 2)
    · exact h5
  calc ∫ ω, ‖V ω - X‖ ^ 2 ∂μ
      = ∫ ω, (‖V ω‖ ^ 2 - 2 * inner ℝ (V ω) X + ‖X‖ ^ 2) ∂μ := h2
    _ = (∫ ω, ‖V ω‖ ^ 2 ∂μ) - 2 * (∫ ω, inner ℝ (V ω) X ∂μ) + ‖X‖ ^ 2 := h7
    _ = (∫ ω, ‖V ω‖ ^ 2 ∂μ) - ‖X‖ ^ 2 := by
      rw [h6, hmean]
      rw [real_inner_self_eq_norm_sq X]
      ring

/- Proof roadmap for `maureySampling`.

Informal proof:
1. Let `X := E[V]` and `Yᵢ := Vᵢ - X`.
2. Rewrite the target as `E[‖(1/k) • ∑ i, Yᵢ‖²]`.
3. Expand the square using the Hilbert inner product:
   `‖∑ i Yᵢ‖² = ∑ i ∑ j ⟪Yᵢ, Yⱼ⟫`.
4. Off-diagonal terms vanish by `integral_centered_inner_eq_zero`.
5. Each diagonal term equals `E[‖Vᵢ‖²] - ‖X‖²` by `integral_centered_norm_sq`.
6. Equality of laws (`hVi_map`) turns every `E[‖Vᵢ‖²]` into `E[‖V‖²]`.
7. Drop the nonnegative term `‖X‖²` to obtain the upper bound
   `E[‖X - (1/k) ∑ i Vᵢ‖²] ≤ E[‖V‖²] / k`.

Lean plan:
* prove the centered helper lemmas above;
* represent centered variables as named local definitions `Yᵢ := Vᵢ i - fun _ => X`
  rather than raw lambdas, so that `MemLp.sub` and `ProbabilityTheory.IndepFun.comp`
  match Mathlib's function expressions without extra coercion noise;
* expand the finite sum with `sum_inner` and `inner_sum`;
* use `Finset.sum_eq_zero` for the off-diagonal part;
* simplify the scalar factor via `(1 / k)^2 * k = 1 / k` using `hk : 0 < k`.
-/

/-- **Lemma 3.1** (Maurey; Pisier 1980).
In a Hilbert space H, if X = 𝔼[V] where V is supported on S, and (V₁, …, Vₖ) are
iid draws from the same distribution, then

  𝔼[‖X - (1/k) ∑ᵢ Vᵢ‖²] ≤ 𝔼[‖V‖²] / k  ≤  (sup_{U ∈ S} ‖U‖²) / k.

**Proof.** Expand ‖(1/k) ∑ᵢ (Vᵢ - X)‖². By iid and zero-mean:
  cross terms vanish, diagonal gives 𝔼[‖V - X‖²]/k ≤ 𝔼[‖V‖²]/k. -/
-- Pointwise norm identity for the centered representation in Maurey's lemma.
private lemma maurey_norm_algebra_rewrite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    {k : ℕ} (hk : 0 < k) (X : H) (Vᵢ : Fin k → H) :
    ‖X - (1 / (k : ℝ)) • ∑ i, Vᵢ i‖ = ‖(1 / (k : ℝ)) • ∑ i, (Vᵢ i - X)‖ := by
  have h_alg : (1 / (k : ℝ)) • ∑ i, (Vᵢ i - X) = - (X - (1 / (k : ℝ)) • ∑ i, Vᵢ i) := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have step2 : (1 / (k:ℝ)) • (k • X) = X := by
      rw [← Nat.cast_smul_eq_nsmul ℝ k X]
      rw [← mul_smul]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [div_mul_cancel₀ 1 hk_ne]
      exact one_smul ℝ X
    rw [step2]
    abel
  rw [h_alg, norm_neg]

-- Final real algebra calculation for Maurey sampling.
private lemma maurey_final_algebraic_step (k : ℕ) (hk : 0 < k) (int_V2 : ℝ) (norm_X2 : ℝ)
    (hnX2 : 0 ≤ norm_X2) :
    (1 / (k : ℝ)) ^ 2 * ((k : ℝ) * (int_V2 - norm_X2)) ≤ int_V2 / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (k : ℝ) > 0 := by
      exact_mod_cast hk
    exact this.ne'
  have h_nonneg : (0 : ℝ) ≤ norm_X2 / (k : ℝ) := by
    have h_den : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.le
    exact div_nonneg hnX2 h_den
  have h_sub : (1 / (k : ℝ)) ^ 2 * ((k : ℝ) * (int_V2 - norm_X2)) =
    int_V2 / (k : ℝ) - norm_X2 / (k : ℝ) := by
    calc
      (1 / (k : ℝ)) ^ 2 * ((k : ℝ) * (int_V2 - norm_X2))
        = ((1 / (k : ℝ)) * (1 / (k : ℝ))) * ((k : ℝ) * (int_V2 - norm_X2)) := by ring
      _ = (1 / (k : ℝ)) * ((1 / (k : ℝ)) * (k : ℝ)) * (int_V2 - norm_X2) := by ring
      _ = (1 / (k : ℝ)) * 1 * (int_V2 - norm_X2) := by rw [one_div_mul_cancel hk0]
      _ = (1 / (k : ℝ)) * (int_V2 - norm_X2) := by ring
      _ = int_V2 / (k : ℝ) - norm_X2 / (k : ℝ) := by ring
  rw [h_sub]
  linarith

private lemma integral_norm_smul_sum_centered_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} {V : Ω → H} {Vᵢ : Fin k → Ω → H}
    (hVi_L2 : ∀ i, MemLp (Vᵢ i) 2 μ)
    (hVi_mean : ∀ i, ∫ ω, Vᵢ i ω ∂μ = ∫ ω, V ω ∂μ)
    (hVi_indep : iIndepFun (m := fun _ => inferInstance) Vᵢ μ) :
    let X := ∫ ω, V ω ∂μ
    let Y : Fin k → Ω → H := fun i => Vᵢ i - fun _ => X
    ∫ ω, ‖(1 / k : ℝ) • ∑ i, Y i ω‖ ^ 2 ∂μ =
      (1 / k : ℝ) ^ 2 * ∑ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ := by
  intro X Y
  have hY_L2 : ∀ i, MemLp (Y i) 2 μ := fun i =>
    by simpa [Y, X] using (hVi_L2 i).sub (MeasureTheory.memLp_const X)
  -- Pull out scalar from norm
  rw [show (fun ω => ‖(1 / k : ℝ) • ∑ i, Y i ω‖ ^ 2) =
    fun ω => (1 / k : ℝ) ^ 2 * ‖∑ i, Y i ω‖ ^ 2 by
    ext ω
    rw [norm_smul, mul_pow]
    have : ‖(1 / k : ℝ)‖ ^ 2 = (1 / k : ℝ) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [this]]
  -- Pull out scalar from integral
  rw [integral_const_mul]
  -- Expand squared norm into sum of inner products
  rw [show (fun ω => ‖∑ i, Y i ω‖ ^ 2) = fun ω => ∑ i, ∑ j, @inner ℝ H _ (Y i ω) (Y j ω) by
    ext ω
    rw [← real_inner_self_eq_norm_sq]
    simp_rw [sum_inner, inner_sum]]
  -- Bring integral inside the double sum
  have h_integral_sum : ∫ (ω : Ω), (∑ i, ∑ j, @inner ℝ H _ (Y i ω) (Y j ω)) ∂μ =
    ∑ i, ∑ j, ∫ (ω : Ω), @inner ℝ H _ (Y i ω) (Y j ω) ∂μ := by
    rw [integral_finsetSum]
    · congr 1
      ext i
      rw [integral_finsetSum]
      intro j _
      have h_prod : Integrable (fun a => ‖Y i a‖ * ‖Y j a‖) μ := by
        exact (hY_L2 i).norm.integrable_mul (hY_L2 j).norm
      refine Integrable.mono h_prod ?_ ?_
      · exact AEStronglyMeasurable.inner (hY_L2 i).aestronglyMeasurable
          (hY_L2 j).aestronglyMeasurable
      · filter_upwards [] with a
        have h1 : ‖inner ℝ (Y i a) (Y j a)‖ ≤ ‖Y i a‖ * ‖Y j a‖ :=
          norm_inner_le_norm (Y i a) (Y j a)
        have h2 : ‖‖Y i a‖ * ‖Y j a‖‖ = ‖Y i a‖ * ‖Y j a‖ := by
          exact Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        rw [h2]
        exact h1
    · intro j _
      apply integrable_finsetSum
      intro k _
      have h_prod : Integrable (fun a => ‖Y j a‖ * ‖Y k a‖) μ := by
        exact (hY_L2 j).norm.integrable_mul (hY_L2 k).norm
      refine Integrable.mono h_prod ?_ ?_
      · exact AEStronglyMeasurable.inner (hY_L2 j).aestronglyMeasurable
          (hY_L2 k).aestronglyMeasurable
      · filter_upwards [] with a
        have h1 : ‖inner ℝ (Y j a) (Y k a)‖ ≤ ‖Y j a‖ * ‖Y k a‖ :=
          norm_inner_le_norm (Y j a) (Y k a)
        have h2 : ‖‖Y j a‖ * ‖Y k a‖‖ = ‖Y j a‖ * ‖Y k a‖ := by
          exact Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        rw [h2]
        exact h1
  rw [h_integral_sum]
  -- Cancel off-diagonal terms using integral_centered_inner_eq_zero
  have h_off_diag : ∑ i, ∑ j, ∫ (ω : Ω), @inner ℝ H _ (Y i ω) (Y j ω) ∂μ =
    ∑ i, ∫ (ω : Ω), @inner ℝ H _ (Y i ω) (Y i ω) ∂μ := by
    calc
      ∑ i, ∑ j, ∫ (ω : Ω), inner ℝ (Y i ω) (Y j ω) ∂μ =
        ∑ i, (∫ (ω : Ω), inner ℝ (Y i ω) (Y i ω) ∂μ +
          ∑ j ∈ Finset.univ.erase i, ∫ (ω : Ω), inner ℝ (Y i ω) (Y j ω) ∂μ) := by
        apply Finset.sum_congr rfl
        intro i _
        symm
        exact Finset.add_sum_erase Finset.univ (fun j ↦ ∫ (ω : Ω), inner ℝ (Y i ω) (Y j ω) ∂μ)
          (Finset.mem_univ i)
      _ = ∑ i, ∫ (ω : Ω), inner ℝ (Y i ω) (Y i ω) ∂μ := by
        rw [Finset.sum_add_distrib]
        rw [show ∑ i, ∑ j ∈ Finset.univ.erase i, ∫ (ω : Ω), inner ℝ (Y i ω) (Y j ω) ∂μ = 0 by
          apply Finset.sum_eq_zero
          intro i _
          apply Finset.sum_eq_zero
          intro j hj
          exact integral_centered_inner_eq_zero hVi_L2 hVi_mean hVi_indep
            (Finset.mem_erase.mp hj).1.symm, add_zero]
  rw [h_off_diag]
  -- Rewrite diagonal inner products back to squared norms
  rw [show ∑ i, ∫ (ω : Ω), @inner ℝ H _ (Y i ω) (Y i ω) ∂μ = ∑ i, ∫ (ω : Ω), ‖Y i ω‖ ^ 2 ∂μ by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext ω
    exact real_inner_self_eq_norm_sq (Y i ω)]

/-- **Maurey's sampling lemma** (Telgarsky, Lemma 3.1, first display). The mean of `k` independent
copies of a square integrable random vector `V` has a mean squared distance of at most
`𝔼 ‖V‖² / k` from `𝔼 V`. -/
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
  let X := ∫ ω, V ω ∂μ_prob
  -- Equal laws give equal means, so no separate mean hypothesis is needed.
  have hVi_mean : ∀ i, ∫ ω, Vᵢ i ω ∂μ_prob = ∫ ω, V ω ∂μ_prob := fun i =>
    (⟨(hVi_L2 i).aestronglyMeasurable.aemeasurable, hV_L2.aestronglyMeasurable.aemeasurable,
      hVi_map i⟩ : IdentDistrib (Vᵢ i) V μ_prob μ_prob).integral_eq
  let Y : Fin k → Ω → H := fun i => Vᵢ i - fun _ => X
  /-
  Step 1: rewrite the target using the centered variables `Y i = Vᵢ i - X`.

  The algebra is:
    X - (1/k) • ∑ i Vᵢ i
      = -(1/k) • ∑ i (Vᵢ i - X)
      = -(1/k) • ∑ i Y i.
  Since the norm square is unchanged by negation, the left-hand side becomes
    E[‖(1/k) • ∑ i Yᵢ‖²].

  In Lean, this should be done by:
  * expanding `Y` and `X`;
  * using `Finset.smul_sum`, `smul_sub`, and `Finset.sum_const`;
  * simplifying `(∑ i, X) = k • X`;
  * using `norm_neg`.
  -/
  have hrewrite :
      ∫ ω, ‖X - (1 / k : ℝ) • ∑ i, Vᵢ i ω‖ ^ 2 ∂μ_prob =
        ∫ ω, ‖(1 / k : ℝ) • ∑ i, Y i ω‖ ^ 2 ∂μ_prob := by
    congr 1; ext ω; congr 1; exact maurey_norm_algebra_rewrite hk X (fun i => Vᵢ i ω)
  /-
  Step 2: expand the squared norm of the finite sum.

  For each `ω`,
    ‖∑ i Yᵢ ω‖² = ⟪∑ i Yᵢ ω, ∑ j Yⱼ ω⟫
                = ∑ i ∑ j ⟪Yᵢ ω, Yⱼ ω⟫.
  After multiplying by `(1/k)^2` and integrating, the off-diagonal terms
  (`i ≠ j`) vanish by `integral_centered_inner_eq_zero`.

  The intended Lean implementation is:
  * rewrite `‖z‖²` as `inner ℝ z z` using `real_inner_self_eq_norm_sq`;
  * expand with `sum_inner` and `inner_sum`;
  * use `MeasureTheory.integral_finset_sum` twice;
  * split the resulting double sum into diagonal and off-diagonal parts;
  * kill the off-diagonal part with `integral_centered_inner_eq_zero`.
  -/
  have hexpand :
      ∫ ω, ‖(1 / k : ℝ) • ∑ i, Y i ω‖ ^ 2 ∂μ_prob =
        (1 / k : ℝ) ^ 2 *
          ∑ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ_prob :=
    integral_norm_smul_sum_centered_eq hVi_L2 hVi_mean hVi_indep
  /-
  Step 3: compute each diagonal term.

  For every `i`,
    E[‖Yᵢ‖²] = E[‖Vᵢ - X‖²]
             = E[‖Vᵢ‖²] - ‖X‖²
  by `integral_centered_norm_sq`, since `E[Vᵢ] = X`.
  -/
  have hdiag :
      ∀ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ_prob =
        ∫ ω, ‖Vᵢ i ω‖ ^ 2 ∂μ_prob - ‖X‖ ^ 2 := fun i =>
    by simpa [Y, X] using integral_centered_norm_sq (hVi_L2 i) (hVi_mean i)
  /-
  Step 4: transport second moments from each `Vᵢ` back to `V` using equality of laws.

  Since `Measure.map (Vᵢ i) μ_prob = Measure.map V μ_prob`, we have
    E[‖Vᵢ i‖²] = E[‖V‖²].
  This is exactly `integral_norm_sq_eq_of_map_eq`.
  -/
  have hmoment :
      ∀ i, ∫ ω, ‖Vᵢ i ω‖ ^ 2 ∂μ_prob = ∫ ω, ‖V ω‖ ^ 2 ∂μ_prob := fun i =>
    integral_norm_sq_eq_of_map_eq (hVi_L2 i) hV_L2 (hVi_map i)
  /-
  Final algebraic collapse.

  Substituting `hdiag` and `hmoment` into `hexpand` yields
    E[‖(1/k) • ∑ i Yᵢ‖²]
      = (1/k)^2 * ∑ i (E[‖V‖²] - ‖X‖²)
      = (1/k)^2 * k * (E[‖V‖²] - ‖X‖²).
  Since `‖X‖² ≥ 0`, we may drop the subtractive term and obtain
    ≤ (1/k)^2 * k * E[‖V‖²] = E[‖V‖²] / k.

  The remaining Lean work is a finite-sum simplification plus the elementary real
  arithmetic identity `(1 / k : ℝ)^2 * k = 1 / k`, using `hk : 0 < k`.
  -/
  have hfinal :
      ∫ ω, ‖X - (1 / k : ℝ) • ∑ i, Vᵢ i ω‖ ^ 2 ∂μ_prob ≤
        (∫ ω, ‖V ω‖ ^ 2 ∂μ_prob) / k := by
    rw [hrewrite, hexpand]
    simp_rw [hdiag, hmoment]
    rw [show ∑ i : Fin k, (∫ (ω : Ω), ‖V ω‖ ^ 2 ∂μ_prob - ‖X‖ ^ 2) =
      (k : ℝ) * (∫ (ω : Ω), ‖V ω‖ ^ 2 ∂μ_prob - ‖X‖ ^ 2) by simp; ring]
    exact maurey_final_algebraic_step k hk (∫ (ω : Ω), ‖V ω‖ ^ 2 ∂μ_prob) (‖X‖ ^ 2) (sq_nonneg _)
  simpa [X] using hfinal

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

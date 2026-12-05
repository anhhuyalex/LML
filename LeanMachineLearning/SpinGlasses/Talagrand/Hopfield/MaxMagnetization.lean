/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpMoment
public import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussianSquare
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral

/-!
# Lemma 4.5.7: moments of the largest squared magnetization

Talagrand, *Spin Glasses*, Section 4.5, Lemma 4.5.7, (4.147)–(4.150). For the pattern array with
pivot column `k₀` equal to `1` and independent uniform signs elsewhere (the book's (4.20)), let
`T = max_σ ‖m(σ)‖² = max_σ ∑_{j ≤ M} m_j(σ)²` (4.147), where `m(σ) = N⁻¹ ∑ i, σ i η i` is
`hopfieldMagnetization`.

* `integral_exp_sq_sum_sign_mul_div_le`: (A.24) for one coordinate, `E exp (N m_j(σ)² / 4) ≤ √2`
  for a column of independent uniform signs, from the sub-Gaussian bound of the sign sum.
* `integral_exp_mul_iSup_norm_sq_hopfieldMagnetization_le` (4.150): `E exp (N T / 4) ≤ 2^(2N + M)`.
  The maximum is at most the sum over the `2^N` configurations; for each, the off-pivot coordinates
  are functions of distinct independent columns (`iIndepFun.integral_finset_prod_fiber`) and the
  pivot coordinate is at most `1`.
* `integral_iSup_norm_sq_hopfieldMagnetization_pow_le` (4.148) for any load:
  `E T^k ≤ 8^k ((k / N)^k + ((2N + M) / N)^k)`, by Lemma 3.1.8 with `X = N T / 4`.
* `integral_iSup_norm_sq_hopfieldMagnetization_pow_le_of_card_le` (4.148)–(4.149) for `M ≤ N`:
  `E T^k ≤ 24^k (1 + (k / N)^k)`, and `E T^k ≤ 32^k` for `k ≤ N`.
* `norm_sq_hopfieldMagnetization_le`: `‖m(σ)‖² ≤ M`.
* `integral_exp_mul_iSup_norm_sq_hopfieldMagnetization_le_of_card_le` (Corollary 4.5.8):
  `E exp (C T) ≤ exp (4 C (3 + C))` for `M ≤ N`, by Jensen's inequality from (4.150).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace SpinGlasses

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **(A.24) for a sign sum.** For independent uniform signs `ε i` and any spins `σ`, with
`N = |ι| > 0`, `E exp ((∑ i, ε i σ i)² / (4 N)) ≤ √2`: the overlap `m = N⁻¹ ∑ ε i σ i` of a
random pattern with a fixed configuration satisfies `E exp (N m² / 4) ≤ √2`. -/
theorem integral_exp_sq_sum_sign_mul_div_le [Fintype ι] [IsProbabilityMeasure P]
    (hN : 0 < Fintype.card ι) {ε : ι → Ω → ℤˣ} (hind : iIndepFun ε P)
    (hlaw : ∀ i, HasLaw (ε i) (uniformOn (Set.univ : Set ℤˣ)) P) (σ : ι → ℤˣ) :
    Integrable (fun ω => Real.exp ((∑ i, ((ε i ω : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 /
      (4 * Fintype.card ι))) P ∧
    ∫ ω, Real.exp ((∑ i, ((ε i ω : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 / (4 * Fintype.card ι)) ∂P ≤
      √2 := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : ℝ) ^ 2 = 1 := fun u => by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  have hindR : iIndepFun (fun i ω => ((ε i ω : ℤ) : ℝ)) P :=
    hind.comp (fun _ u => ((u : ℤ) : ℝ)) fun _ => measurable_of_countable _
  have hm : ∀ i, AEMeasurable (fun ω => ((ε i ω : ℤ) : ℝ)) P := fun i =>
    (measurable_of_countable fun u : ℤˣ => ((u : ℤ) : ℝ)).comp_aemeasurable (hlaw i).aemeasurable
  have hb : ∀ i, ∀ᵐ ω ∂P, ((ε i ω : ℤ) : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := fun i =>
    Filter.Eventually.of_forall fun ω => by
      rcases Int.units_eq_one_or (ε i ω) with h | h <;> simp [h]
  have h0 : ∀ i, ∫ ω, ((ε i ω : ℤ) : ℝ) ∂P = 0 := fun i => by
    rw [show (fun ω => ((ε i ω : ℤ) : ℝ)) = (fun u : ℤˣ => ((u : ℤ) : ℝ)) ∘ ε i from rfl,
      (hlaw i).integral_comp (measurable_of_countable _).aestronglyMeasurable]
    exact integral_cast_units_uniform
  set x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => ((σ i : ℤ) : ℝ) / √N
  have hx : ‖x‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [x, Real.norm_eq_abs, sq_abs, div_pow, hsq, Real.sq_sqrt hNpos.le,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_one_div_cancel hNpos.ne', Real.sqrt_one]
  have hsub := hasSubgaussianMGF_inner_row_one hindR hm hb h0 x hx
  have key := hsub.integrable_exp_sq_div_and_integral_le one_ne_zero
  have heq : ∀ ω, ⟪(WithLp.toLp 2 fun i => ((ε i ω : ℤ) : ℝ) : EuclideanSpace ℝ ι), x⟫ ^ 2 /
      (4 * ((1 : ℝ≥0) : ℝ)) =
      (∑ i, ((ε i ω : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 / (4 * N) := fun ω => by
    simp only [x, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, NNReal.coe_one]
    have hs : ∑ i, ((σ i : ℤ) : ℝ) / √N * ((ε i ω : ℤ) : ℝ) =
        (∑ i, ((ε i ω : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) / √N := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, div_pow, Real.sq_sqrt hNpos.le]
    field_simp
  simp only [heq] at key
  exact key

/-- **Talagrand (4.150).** For the pattern array with pivot column `k₀` equal to `1` and
independent uniform signs elsewhere, `N = |ι| > 0` and `M = |κ|`, the largest squared magnetization
`T = max_σ ‖m(σ)‖² = max_σ ∑_{j ≤ M} m_j(σ)²` (4.147) satisfies `E exp (N T / 4) ≤ 2^(2N + M)`. -/
theorem integral_exp_mul_iSup_norm_sq_hopfieldMagnetization_le {κ : Type*} [Fintype ι]
    [Fintype κ] [IsProbabilityMeasure P] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) :
    Integrable (fun ω => Real.exp (Fintype.card ι *
      (⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) / 4)) P ∧
    ∫ ω, Real.exp (Fintype.card ι *
      (⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) / 4) ∂P ≤
      2 ^ (2 * Fintype.card ι + Fintype.card κ) := by
  classical
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  -- the disorder enters through the finite sign array
  let A : Ω → (ι × κ → ℤˣ) := fun ω p => ζ p ω
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ (A ω)) P :=
    integrable_comp_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  refine ⟨hfin fun a => Real.exp (N * (⨆ σ : ι → ℤˣ,
    ‖hopfieldMagnetization (fun i k => a (i, k)) σ‖ ^ 2) / 4), ?_⟩
  -- one configuration: the pivot coordinate is deterministic, the others are independent
  have hone : ∀ σ : ι → ℤˣ, ∫ ω, Real.exp (N * ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2
      / 4) ∂P ≤ Real.exp (N / 4) * √2 ^ Fintype.card κ := by
    intro σ
    set g : κ → Ω → ℝ := fun j ω =>
      (∑ i, ((ζ (i, j) ω : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 / (4 * N)
    have hsplit : ∀ ω, N * ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2 / 4 =
        g k₀ ω + ∑ j : {j // j ≠ k₀}, g j ω := fun ω => by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_div,
        Fintype.sum_eq_add_sum_subtype_ne _ k₀]
      simp only [g, hopfieldMagnetization_apply, Real.norm_eq_abs, sq_abs, ← hNdef]
      congr 1
      · field_simp
      · exact Finset.sum_congr rfl fun j _ => by field_simp
    have hpivg : ∀ ω, g k₀ ω ≤ N / 4 := fun ω => by
      have hs : |∑ i, ((ζ (i, k₀) ω : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)| ≤ N := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ i, |((ζ (i, k₀) ω : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)| = 1 := fun i => by
          rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h, hpiv]
        simp [this, hNdef]
      have h2 : (∑ i, ((ζ (i, k₀) ω : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 ≤ N ^ 2 :=
        sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
      simp only [g]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    -- the off-pivot columns are independent blocks
    have hcol : ∀ j : {j // j ≠ k₀}, ∫ ω, Real.exp (g j ω) ∂P ≤ √2 := fun j =>
      (integral_exp_sq_sum_sign_mul_div_le hN
        (hind.precomp (g := fun i => (⟨(i, j.1), j.2⟩ : {p : ι × κ // p.2 ≠ k₀}))
          fun a b h => (Prod.mk.inj (congrArg Subtype.val h)).1)
        (fun i => hlaw ⟨(i, j.1), j.2⟩) σ).2
    have hprod := hind.integral_finset_prod_fiber (fun q => (hlaw q).aemeasurable)
      (fun q => (⟨q.1.2, q.2⟩ : {j // j ≠ k₀}))
      (fun j c => Real.exp ((∑ i, ((c ⟨⟨(i, j.1), j.2⟩, rfl⟩ : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 /
        (4 * N))) (fun j => measurable_of_countable _) Finset.univ
    calc ∫ ω, Real.exp (N * ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2 / 4) ∂P
        ≤ ∫ ω, Real.exp (N / 4) * ∏ j : {j // j ≠ k₀}, Real.exp (g j ω) ∂P := by
          refine integral_mono (hfin fun a => Real.exp (N *
            ‖hopfieldMagnetization (fun i k => a (i, k)) σ‖ ^ 2 / 4))
            (hfin fun a => Real.exp (N / 4) * ∏ j : {j // j ≠ k₀}, Real.exp
              ((∑ i, ((a (i, j.1) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 / (4 * N))) fun ω => ?_
          rw [hsplit, Real.exp_add, Real.exp_sum]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hpivg ω))
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = Real.exp (N / 4) * ∏ j : {j // j ≠ k₀}, ∫ ω, Real.exp (g j ω) ∂P := by
          rw [integral_const_mul]
          exact congrArg _ hprod
      _ ≤ Real.exp (N / 4) * √2 ^ Fintype.card κ := by
          gcongr
          calc ∏ j : {j // j ≠ k₀}, ∫ ω, Real.exp (g j ω) ∂P
              ≤ ∏ _j : {j // j ≠ k₀}, √2 :=
                Finset.prod_le_prod₀ (fun j _ => integral_nonneg fun _ => (Real.exp_pos _).le)
                  fun j _ => hcol j
            _ ≤ √2 ^ Fintype.card κ := by
                rw [Finset.prod_const, Finset.card_univ]
                exact pow_le_pow_right₀ (Real.one_le_sqrt.2 one_le_two)
                  (Fintype.card_subtype_le _)
  -- the maximum is at most the sum over configurations
  have hmax : ∀ ω, Real.exp (N * (⨆ σ : ι → ℤˣ,
      ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) / 4) ≤
      ∑ σ : ι → ℤˣ, Real.exp (N * ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2 / 4) :=
    fun ω => by
      obtain ⟨σ₀, hσ₀⟩ := exists_eq_ciSup_of_finite (f := fun σ : ι → ℤˣ =>
        ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2)
      rw [← hσ₀]
      exact Finset.single_le_sum (f := fun σ : ι → ℤˣ => Real.exp (N *
        ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2 / 4))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ σ₀)
  have hexp : Real.exp (N / 4) ≤ 2 ^ Fintype.card ι := by
    rw [hNdef, div_eq_mul_one_div, Real.exp_nat_mul]
    gcongr
    calc Real.exp (1 / 4) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log two_pos
  calc ∫ ω, Real.exp (N * (⨆ σ : ι → ℤˣ,
        ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) / 4) ∂P
      ≤ ∫ ω, ∑ σ : ι → ℤˣ, Real.exp (N *
          ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2 / 4) ∂P :=
        integral_mono (hfin fun a => Real.exp (N * (⨆ σ : ι → ℤˣ,
          ‖hopfieldMagnetization (fun i k => a (i, k)) σ‖ ^ 2) / 4))
          (hfin fun a => ∑ σ : ι → ℤˣ, Real.exp (N *
            ‖hopfieldMagnetization (fun i k => a (i, k)) σ‖ ^ 2 / 4)) hmax
    _ = ∑ σ : ι → ℤˣ, ∫ ω, Real.exp (N *
          ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2 / 4) ∂P :=
        integral_finsetSum _ fun σ _ => hfin fun a => Real.exp (N *
          ‖hopfieldMagnetization (fun i k => a (i, k)) σ‖ ^ 2 / 4)
    _ ≤ ∑ _σ : ι → ℤˣ, Real.exp (N / 4) * √2 ^ Fintype.card κ :=
        Finset.sum_le_sum fun σ _ => hone σ
    _ ≤ 2 ^ (2 * Fintype.card ι + Fintype.card κ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_units_int,
          nsmul_eq_mul, pow_add, two_mul, pow_add]
        push_cast
        have h2 : √2 ^ Fintype.card κ ≤ 2 ^ Fintype.card κ :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) _
        have h0 : (0 : ℝ) ≤ 2 ^ Fintype.card ι := by positivity
        calc (2 : ℝ) ^ Fintype.card ι * (Real.exp (N / 4) * √2 ^ Fintype.card κ)
            ≤ 2 ^ Fintype.card ι * (2 ^ Fintype.card ι * 2 ^ Fintype.card κ) := by gcongr
          _ = _ := by ring

/-- **Talagrand (4.148), any load.** With `T = max_σ ‖m(σ)‖²` as in (4.150), for every `k`,
`E T^k ≤ 8^k ((k / N)^k + ((2N + M) / N)^k)`. -/
theorem integral_iSup_norm_sq_hopfieldMagnetization_pow_le {κ : Type*} [Fintype ι]
    [Fintype κ] [IsProbabilityMeasure P] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (k : ℕ) :
    Integrable (fun ω =>
      (⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) ^ k) P ∧
    ∫ ω, (⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) ^ k ∂P ≤
      8 ^ k * (((k : ℝ) / Fintype.card ι) ^ k +
        ((2 * Fintype.card ι + Fintype.card κ : ℝ) / Fintype.card ι) ^ k) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  set T : Ω → ℝ := fun ω =>
    ⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2 with hTdef
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω =>
    (sq_nonneg _).trans (le_ciSup (f := fun σ : ι → ℤˣ =>
      ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) (Finite.bddAbove_range _) fun _ => 1)
  obtain ⟨hint, hexp⟩ := integral_exp_mul_iSup_norm_sq_hopfieldMagnetization_le k₀ hN hpiv hind hlaw
  set C : ℝ := (2 * N + Fintype.card κ) * Real.log 2
  have hC : (2 : ℝ) ^ (2 * Fintype.card ι + Fintype.card κ) = Real.exp C := by
    have hCn : C = ((2 * Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * Real.log 2 := by
      simp only [C, hNdef]
      push_cast
      ring
    rw [hCn, Real.exp_nat_mul, Real.exp_log two_pos]
  have hmom := integral_pow_le_of_integral_exp_le (μ := P) (X := fun ω => N * T ω / 4)
    (ae_of_all _ fun ω => by have := hT0 ω; positivity) hint (hexp.trans hC.le) k
  have hTX : ∀ ω, T ω ^ k = (4 / N) ^ k * (N * T ω / 4) ^ k := fun ω => by
    rw [← mul_pow]
    congr 1
    field_simp
  have hC0 : 0 ≤ C := by positivity
  have hCle : C ≤ 2 * N + Fintype.card κ := by
    have := Real.log_two_lt_d9
    have h0 : (0 : ℝ) ≤ 2 * N + Fintype.card κ := by positivity
    calc C ≤ (2 * N + Fintype.card κ) * 1 := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = _ := mul_one _
  refine ⟨(hmom.1.const_mul ((4 / N) ^ k)).congr (ae_of_all _ fun ω => (hTX ω).symm), ?_⟩
  calc ∫ ω, T ω ^ k ∂P = (4 / N) ^ k * ∫ ω, (N * T ω / 4) ^ k ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun ω => hTX ω)
    _ ≤ (4 / N) ^ k * (2 ^ k * ((k : ℝ) ^ k + C ^ k)) := by gcongr; exact hmom.2
    _ = 8 ^ k * (((k : ℝ) / N) ^ k + (C / N) ^ k) := by
        rw [div_pow, div_pow, div_pow, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
        field_simp
        rw [mul_pow, mul_comm]
    _ ≤ 8 ^ k * (((k : ℝ) / N) ^ k + ((2 * N + Fintype.card κ) / N) ^ k) := by
        gcongr

/-- **Talagrand Lemma 4.5.7, (4.148)–(4.149).** For the pivot pattern array with `M ≤ N`, the
largest squared magnetization `T = max_σ ‖m(σ)‖²` satisfies `E T^k ≤ 24^k (1 + (k / N)^k)` for
every `k`, and `E T^k ≤ 32^k` for `k ≤ N`. -/
theorem integral_iSup_norm_sq_hopfieldMagnetization_pow_le_of_card_le {κ : Type*} [Fintype ι]
    [Fintype κ] [IsProbabilityMeasure P] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) (k : ℕ) :
    ∫ ω, (⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) ^ k ∂P ≤
      24 ^ k * (1 + ((k : ℝ) / Fintype.card ι) ^ k) ∧
    (k ≤ Fintype.card ι →
      ∫ ω, (⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) ^ k ∂P ≤
        32 ^ k) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  have h := (integral_iSup_norm_sq_hopfieldMagnetization_pow_le k₀ hN hpiv hind hlaw k).2
  have h3 : (2 * N + Fintype.card κ) / N ≤ 3 := by
    rw [div_le_iff₀ hNpos]
    have : (Fintype.card κ : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hM
    linarith
  have h3' : ((2 * N + Fintype.card κ) / N) ^ k ≤ 3 ^ k :=
    pow_le_pow_left₀ (by positivity) h3 k
  have hkN0 : 0 ≤ ((k : ℝ) / N) ^ k := by positivity
  refine ⟨h.trans ?_, fun hk => ?_⟩
  · calc (8 : ℝ) ^ k * (((k : ℝ) / N) ^ k + ((2 * N + Fintype.card κ) / N) ^ k)
        ≤ 8 ^ k * (3 ^ k * ((k : ℝ) / N) ^ k + 3 ^ k) := by
          gcongr
          exact le_mul_of_one_le_left hkN0 (one_le_pow₀ (by norm_num))
      _ = 24 ^ k * (1 + ((k : ℝ) / N) ^ k) := by
          rw [show (24 : ℝ) = 8 * 3 by norm_num, mul_pow]
          ring
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hkN : ((k : ℝ) / N) ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hNpos).2 (by rw [hNdef]; exact_mod_cast hk))
    refine h.trans ?_
    calc (8 : ℝ) ^ k * (((k : ℝ) / N) ^ k + ((2 * N + Fintype.card κ) / N) ^ k)
        ≤ 8 ^ k * (1 ^ k + 3 ^ k) := by rw [one_pow]; gcongr
      _ ≤ 8 ^ k * (1 + 3) ^ k := by gcongr; exact pow_add_pow_le zero_le_one (by norm_num) hk0.ne'
      _ = 32 ^ k := by rw [← mul_pow]; norm_num

omit [MeasurableSpace Ω] in
/-- The squared magnetization of any configuration is at most the number of patterns:
`‖m(σ)‖² ≤ M`, since each row of signs has norm `√M`. -/
theorem norm_sq_hopfieldMagnetization_le {κ : Type*} [Fintype ι] [Fintype κ]
    (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) :
    ‖hopfieldMagnetization η σ‖ ^ 2 ≤ Fintype.card κ := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hN | hN
  · simp [hopfieldMagnetization_def, hN]
  have hrow : ∀ i, ‖((σ i : ℤ) : ℝ) • (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) :
      EuclideanSpace ℝ κ)‖ = √(Fintype.card κ) := fun i => by
    rw [norm_smul, ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 _ : EuclideanSpace ℝ κ)),
      norm_sq_sign_row]
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  have hle : ‖hopfieldMagnetization η σ‖ ≤ √(Fintype.card κ) := by
    rw [hopfieldMagnetization_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ i, ((σ i : ℤ) : ℝ) •
          (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)‖
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, √(Fintype.card κ) := by
          gcongr
          exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => hrow i))
      _ = √(Fintype.card κ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]
  calc ‖hopfieldMagnetization η σ‖ ^ 2 ≤ √(Fintype.card κ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = Fintype.card κ := Real.sq_sqrt (by positivity)

/-- **Talagrand, Corollary 4.5.8.** For the pivot pattern array with `M ≤ N` and `C ≥ 0`, the
largest squared magnetization `T = max_σ ‖m(σ)‖²` satisfies `E exp (C T) ≤ exp (4 C (3 + C))`.
For `4 C ≤ N` this is Jensen's inequality for `y ↦ y^(4C/N)` applied to (4.150); for `N < 4 C` it
follows from `T ≤ M ≤ N`. -/
theorem integral_exp_mul_iSup_norm_sq_hopfieldMagnetization_le_of_card_le {κ : Type*}
    [Fintype ι] [Fintype κ] [IsProbabilityMeasure P] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun ω => Real.exp (C *
      ⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2)) P ∧
    ∫ ω, Real.exp (C *
      ⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) ∂P ≤
      Real.exp (4 * C * (3 + C)) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  have hMN : (Fintype.card κ : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hM
  set T : Ω → ℝ := fun ω =>
    ⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2 with hTdef
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω =>
    (sq_nonneg _).trans (le_ciSup (f := fun σ : ι → ℤˣ =>
      ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) (Finite.bddAbove_range _) fun _ => 1)
  have hTN : ∀ ω, T ω ≤ N := fun ω =>
    (ciSup_le fun σ => norm_sq_hopfieldMagnetization_le _ σ).trans hMN
  let A : Ω → (ι × κ → ℤˣ) := fun ω p => ζ p ω
  have hint : Integrable (fun ω => Real.exp (C * T ω)) P :=
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) (fun a =>
      Real.exp (C * ⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => a (i, k)) σ‖ ^ 2))
  refine ⟨hint, ?_⟩
  have hfinal : 12 * C ≤ 4 * C * (3 + C) := by nlinarith
  rcases le_or_gt (4 * C) N with hCN | hCN
  · -- Jensen for `y ↦ y ^ p`, `p = 4 C / N ≤ 1`
    set p : ℝ := 4 * C / N
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := (div_le_one hNpos).2 hCN
    obtain ⟨hint4, hexp⟩ :=
      integral_exp_mul_iSup_norm_sq_hopfieldMagnetization_le k₀ hN hpiv hind hlaw
    have hJ := integral_rpow_le_rpow_integral hp0 hp1
      (ae_of_all P fun ω => (Real.exp_pos (N * T ω / 4)).le) hint4
    have hpow : ∀ ω, Real.exp (N * T ω / 4) ^ p = Real.exp (C * T ω) := fun ω => by
      rw [← Real.exp_mul]
      congr 1
      simp only [p]
      field_simp
    simp only [hpow] at hJ
    have hlog : (2 * N + Fintype.card κ) * Real.log 2 * p ≤ 12 * C := by
      have := Real.log_two_lt_d9
      have h3 : 2 * N + Fintype.card κ ≤ 3 * N := by linarith
      calc (2 * N + Fintype.card κ) * Real.log 2 * p ≤ (3 * N) * 1 * p := by
            gcongr; linarith
        _ = 12 * C := by simp only [p]; field_simp; ring
    calc ∫ ω, Real.exp (C * T ω) ∂P ≤ (∫ ω, Real.exp (N * T ω / 4) ∂P) ^ p := hJ.2
      _ ≤ ((2 : ℝ) ^ (2 * Fintype.card ι + Fintype.card κ)) ^ p := by
          gcongr
      _ = Real.exp ((2 * N + Fintype.card κ) * Real.log 2 * p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos two_pos]
          congr 1
          rw [hNdef]
          push_cast
          ring
      _ ≤ Real.exp (4 * C * (3 + C)) := Real.exp_le_exp.2 (hlog.trans hfinal)
  · -- small `N`: `T ≤ N < 4 C`
    have hb : ∀ ω, Real.exp (C * T ω) ≤ Real.exp (4 * C * (3 + C)) := fun ω => by
      refine Real.exp_le_exp.2 ?_
      have : C * T ω ≤ C * (4 * C) := mul_le_mul_of_nonneg_left ((hTN ω).trans hCN.le) hC
      nlinarith
    calc ∫ ω, Real.exp (C * T ω) ∂P ≤ ∫ _ω, Real.exp (4 * C * (3 + C)) ∂P :=
          integral_mono hint (integrable_const _) hb
      _ = Real.exp (4 * C * (3 + C)) := by simp

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.DeterministicEquivalent
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
import Mathlib.Probability.Moments.Variance

/-!
# Sample covariance matrices with a random population covariance

Let `K = n⁻¹ ∑ᵢ (B zᵢ) (B zᵢ)ᵀ` with independent standardised entries `zᵢ`, where the matrix `B`
is random and independent of the `zᵢ`. Write `g_M(ν) = tr (M (M + ν)⁻¹) / d`. If
`g_{B Bᵀ}(ν) → m₀(ν)` in mean for every `ν > 0`, `‖B Bᵀ‖` is bounded with probability tending to
one and `d / n → c > 0`, then `g_K(λ) → m` in mean, where `m = m₀(λ / (1 - c m))`.

The conclusion has the same form as the hypothesis, so the theorem can be iterated along a product
of random matrices.

## Main results

* `ProbabilityTheory.tendsto_integral_abs_trace_resolvent_sub_of_random_population`.

## References

* J. W. Silverstein and Z. D. Bai, *On the empirical distribution of eigenvalues of a class of
  large dimensional random matrices*, Journal of Multivariate Analysis 54 (1995), for a
  deterministic population. The random-population form stated here is not quoted from a source.
-/

public section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- `g_M(ν) = tr (M (M + ν)⁻¹) / dim`. -/
local notation "𝔤[" n ", " M ", " ν "]" =>
  (Matrix.trace (M * (M + (ν : ℝ) • 1)⁻¹) / (Fintype.card n : ℝ))

/-- The solution of `ν (1 - c g(ν)) = λ` with antitone `g` lies between two points at which the
left-hand side is on either side of `λ`. -/
private lemma mem_Icc_of_selfConsistent {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Ioi 0))
    {c lam ν a b : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) (hν : 0 < ν) (ha : 0 < a) (hb : 0 < b)
    (heq : ν * (1 - c * g ν) = lam) (hlow : a * (1 - c * g a) < lam)
    (hup : lam < b * (1 - c * g b)) : ν ∈ Set.Icc a b := by
  constructor
  · by_contra h
    push Not at h
    have h1 : lam ≤ ν * (1 - c * g a) := by
      rw [← heq]
      have := mul_le_mul_of_nonneg_left (hg hν ha h.le) hc
      exact mul_le_mul_of_nonneg_left (by linarith) hν.le
    have h2 : 0 < 1 - c * g a := pos_of_mul_pos_right (hlam.trans_le h1) hν.le
    exact (h1.trans (mul_le_mul_of_nonneg_right h.le h2.le)).not_gt hlow
  · by_contra h
    push Not at h
    have h1 : ν * (1 - c * g b) ≤ lam := by
      rw [← heq]
      have := mul_le_mul_of_nonneg_left (hg hb hν h.le) hc
      exact mul_le_mul_of_nonneg_left (by linarith) hν.le
    have h2 : 0 < 1 - c * g b := pos_of_mul_pos_right (hlam.trans hup) hb.le
    exact ((mul_le_mul_of_nonneg_right h.le h2.le).trans h1).not_gt hup

/-- **Stability of the self-consistent equation** `ν (1 - c g(ν)) = λ`: if `g` is close to `m₀ₐ`
and `m₀ᵦ` at two points bracketing the solution, then `g(ν)` is close to the limit `m`. -/
private lemma abs_selfConsistent_sub_le {g : ℝ → ℝ} (hanti : AntitoneOn g (Set.Ioi 0))
    {c lam ν a b δ m m0a m0b : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) (hν : 0 < ν)
    (hg : g ν ∈ Set.Icc (0 : ℝ) 1) (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ)
    (hνeq : ν * (1 - c * g ν) = lam) (hlow : a * (1 - c * (m0a - δ)) < lam)
    (hup : lam < b * (1 - c * (m0b + δ))) (hm : m ∈ Set.Icc m0b m0a)
    (hm1 : m ∈ Set.Icc (0 : ℝ) 1) (hgap : m0a - m0b ≤ (b - a) / a) :
    |g ν - m| ≤ (b - a) / a + (1 + 1 / δ) * (|g a - m0a| + |g b - m0b|) := by
  have hb := ha.trans_le hab
  set ea := |g a - m0a| with hea
  set eb := |g b - m0b| with heb
  have hea0 : 0 ≤ ea := abs_nonneg _
  have heb0 : 0 ≤ eb := abs_nonneg _
  have hgap0 : 0 ≤ (b - a) / a := div_nonneg (sub_nonneg.2 hab) ha.le
  have hδ' : 0 ≤ 1 / δ := (one_div_pos.2 hδ).le
  rcases le_or_gt (ea + eb) δ with h | h
  · have hga := abs_le.1 (show ea ≤ δ by linarith)
    have hgb := abs_le.1 (show eb ≤ δ by linarith)
    have hmem : ν ∈ Set.Icc a b := by
      refine mem_Icc_of_selfConsistent hanti hc hlam hν ha hb hνeq ?_ ?_
      · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left
          (mul_le_mul_of_nonneg_left ?_ hc) 1) ha.le) hlow
        linarith [hga.1]
      · refine hup.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left
          (mul_le_mul_of_nonneg_left ?_ hc) 1) hb.le)
        linarith [hgb.2]
    have h1' := hanti ha hν hmem.1
    have h2' := hanti hν hb hmem.2
    have hle : |g ν - m| ≤ (b - a) / a + (ea + eb) := by
      rw [abs_le]
      have ha' := abs_le.1 hea.ge
      have hb' := abs_le.1 heb.ge
      constructor <;> linarith [hm.1, hm.2, ha'.2, hb'.1]
    nlinarith [mul_nonneg hδ' (add_nonneg hea0 heb0)]
  · have h1' : |g ν - m| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hg.1, hm1.2], by linarith [hg.2, hm1.1]⟩
    have h2' : 1 ≤ 1 / δ * (ea + eb) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hδ, one_mul]
      exact h.le
    linarith

/-- `g_K(λ)` is an integrable function of the samples, for `K = n⁻¹ ∑ᵢ (B zᵢ) (B zᵢ)ᵀ`. -/
private lemma integrable_trace_sample_resolvent {d τ ι : Type*} [Fintype d] [DecidableEq d]
    [Fintype τ] [Fintype ι] (B : Matrix d τ ℝ) (P : Measure (ι → τ → ℝ)) [IsFiniteMeasure P]
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun z : ι → τ → ℝ =>
      𝔤[d, (Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (B *ᵥ z i) (B *ᵥ z i), lam]) P := by
  have hz (i : ι) : Continuous fun z : ι → τ → ℝ => B *ᵥ z i :=
    continuous_const.matrix_mulVec (continuous_apply i)
  have hK : Continuous fun z : ι → τ → ℝ =>
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (B *ᵥ z i) (B *ᵥ z i) :=
    (continuous_finsetSum _ fun i _ => (hz i).matrix_vecMulVec (hz i)).fun_const_smul _
  have hpsd (z : ι → τ → ℝ) := posSemidef_smul_sum_vecMulVec (d := d)
    (c := (Fintype.card ι : ℝ)⁻¹) (by positivity) fun i => B *ᵥ z i
  refine Integrable.of_bound (((hK.matrix_mul (continuous_inv_add_smul_one hK hpsd
    hlam)).matrix_trace).div_const _).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  have := (hpsd z).trace_mul_inv_add_smul_one_div_card_mem_Icc hlam
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

/-- The difference of the normalised traces of `K (K + λ)⁻¹` and `S (S + ν)⁻¹`, in terms of the
resolvents. -/
private lemma trace_resolvent_sub_eq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {K S : Matrix d d ℝ} (hK : K.PosSemidef) (hS : S.PosSemidef) {lam ν : ℝ} (hlam : 0 < lam)
    (hν : 0 < ν) :
    𝔤[d, K, lam] - 𝔤[d, S, ν] = -(lam * ((1 * (K + lam • 1)⁻¹).trace / Fintype.card d -
      ν / lam * (1 * (S + ν • 1)⁻¹).trace / Fintype.card d)) := by
  rw [trace_mul_inv_add_smul_one_eq_card_sub
      ((isUnit_iff_isUnit_det _).1 (hK.isUnit_add_smul_one hlam)),
    trace_mul_inv_add_smul_one_eq_card_sub
      ((isUnit_iff_isUnit_det _).1 (hS.isUnit_add_smul_one hν))]
  simp only [Matrix.one_mul]
  field_simp
  ring

/-- **One deterministic-population step**: conditionally on a population `B` with `‖B Bᵀ‖ ≤ s`,
the normalised trace of `K (K + λ)⁻¹` concentrates at `g_{B Bᵀ}(ν̂)`, where `ν̂` solves the
self-consistent equation. -/
private lemma integral_abs_trace_resolvent_sub_le {d τ ι : Type*} [Fintype d] [DecidableEq d]
    [Fintype τ] [Fintype ι] [Nonempty d] [Nonempty ι] {B : Matrix d τ ℝ} {ρ : ι → τ → Measure ℝ}
    [∀ i t, IsProbabilityMeasure (ρ i t)] {κ s lam : ℝ} (h1 : ∀ i t, ∫ y, y ∂ρ i t = 0)
    (h2 : ∀ i t, ∫ y, y ^ 2 ∂ρ i t = 1) (h4 : ∀ i t, MemLp (fun y => y) 4 (ρ i t)) (hκ : 0 ≤ κ)
    (hmom : ∀ i t, ∫ y, y ^ 4 ∂ρ i t ≤ 3 + κ) (hs : ‖B * Bᵀ‖ ≤ s) (hlam : 0 < lam) :
    ∃ ν : ℝ, 0 < ν ∧ ν * (1 - (Fintype.card d / Fintype.card ι : ℝ) * 𝔤[d, B * Bᵀ, ν]) = lam ∧
      ∫ z, |𝔤[d, (Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (B *ᵥ z i) (B *ᵥ z i), lam] - 𝔤[d, B *
        Bᵀ, ν]|
          ∂Measure.pi (fun i => Measure.pi (ρ i)) ≤
        lam * √(Fintype.card ι * 1 ^ 2 / (lam ^ 2 * Fintype.card d ^ 2) +
          (1 / lam ^ 2 * (1 + Fintype.card d / Fintype.card ι * (s ^ 2 / lam ^ 2)) *
            (√((s ^ 2 + (2 + κ) * Fintype.card d * s ^ 2 / Fintype.card d ^ 2) *
                (3 / lam ^ 2 * (((2 + κ) * Fintype.card d * s ^ 2 + s ^ 2) / Fintype.card ι ^ 2 +
                  s ^ 2 / Fintype.card ι))) + s / Fintype.card d)) ^ 2) := by
  have hS : (B * Bᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose B
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨ν, ⟨hν, hνeq⟩, -⟩ := hS.existsUnique_ridge_selfConsistent hn hlam
  refine ⟨ν, hν, ?_, ?_⟩
  · have h : (Fintype.card d / Fintype.card ι : ℝ) * 𝔤[d, B * Bᵀ, ν] =
        (B * Bᵀ * (B * Bᵀ + ν • 1)⁻¹).trace / Fintype.card ι := by
      field_simp
    rw [h, mul_sub, mul_one, ← mul_div_assoc, ← hνeq]
    ring
  have hde := integral_sq_trace_resolvent_sub_le_of_independent_entries h1 h2 h4 hκ hmom hs hlam
    hν hνeq (1 : Matrix d d ℝ) (a := 1) norm_one.le
  set K : (ι → τ → ℝ) → Matrix d d ℝ := fun z =>
    (Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (B *ᵥ z i) (B *ᵥ z i) with hK
  have hKpsd (z : ι → τ → ℝ) : (K z).PosSemidef :=
    posSemidef_smul_sum_vecMulVec (inv_nonneg.2 hn.le) _
  set e : (ι → τ → ℝ) → ℝ := fun z => ((1 * (K z + lam • 1)⁻¹).trace / Fintype.card d -
    ν / lam * (1 * (B * Bᵀ + ν • 1)⁻¹).trace / Fintype.card d) with he
  have heq (z : ι → τ → ℝ) : 𝔤[d, K z, lam] - 𝔤[d, B * Bᵀ, ν] = -(lam * e z) :=
    trace_resolvent_sub_eq (hKpsd z) hS hlam hν
  have hdiff (z : ι → τ → ℝ) : |𝔤[d, K z, lam] - 𝔤[d, B * Bᵀ, ν]| = lam * |e z| := by
    rw [heq, abs_neg, abs_mul, abs_of_pos hlam]
  have hbound (z : ι → τ → ℝ) : |e z| ≤ 2 / lam := by
    have hg := (hKpsd z).trace_mul_inv_add_smul_one_div_card_mem_Icc hlam
    have hg' := hS.trace_mul_inv_add_smul_one_div_card_mem_Icc hν
    have := hdiff z
    rw [le_div_iff₀ hlam, mul_comm, ← this, abs_le]
    exact ⟨by linarith [hg.1, hg'.2], by linarith [hg.2, hg'.1]⟩
  have hem : AEStronglyMeasurable e (Measure.pi fun i => Measure.pi (ρ i)) := by
    have h := ((integrable_trace_sample_resolvent B (Measure.pi fun i : ι => Measure.pi (ρ i))
      hlam).sub (integrable_const (𝔤[d, B * Bᵀ, ν]))).const_mul (-lam⁻¹)
    refine h.aestronglyMeasurable.congr (ae_of_all _ fun z => ?_)
    change -lam⁻¹ * (𝔤[d, K z, lam] - 𝔤[d, B * Bᵀ, ν]) = e z
    rw [heq]
    field_simp
  have hmem : MemLp (fun z => |e z|) 2 (Measure.pi fun i => Measure.pi (ρ i)) :=
    MemLp.of_bound (by simpa only [Real.norm_eq_abs] using hem.norm) (2 / lam)
      (ae_of_all _ fun z => by simpa using hbound z)
  change ∫ z, |𝔤[d, K z, lam] - 𝔤[d, B * Bᵀ, ν]| ∂(Measure.pi fun i => Measure.pi (ρ i)) ≤ _
  simp only [hdiff, integral_const_mul]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hlam.le
  have hvar := variance_nonneg (fun z => |e z|) (Measure.pi fun i => Measure.pi (ρ i))
  rw [variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, sq_abs] at hvar
  exact (by linarith : (∫ z, |e z| ∂Measure.pi fun i => Measure.pi (ρ i)) ^ 2 ≤
    ∫ z, e z ^ 2 ∂Measure.pi fun i => Measure.pi (ρ i)).trans hde

/-- The bound of one population step, averaged over the samples, at a population with
`‖B Bᵀ‖ ≤ s`. -/
private lemma integral_abs_sub_limit_le {d τ ι : Type*} [Fintype d] [DecidableEq d] [Fintype τ]
    [Fintype ι] [Nonempty d] [Nonempty ι] {B : Matrix d τ ℝ} {ρ : ι → τ → Measure ℝ}
    [∀ i t, IsProbabilityMeasure (ρ i t)] {κ s lam a b c δ m m0a m0b : ℝ}
    (h1 : ∀ i t, ∫ y, y ∂ρ i t = 0) (h2 : ∀ i t, ∫ y, y ^ 2 ∂ρ i t = 1)
    (h4 : ∀ i t, MemLp (fun y => y) 4 (ρ i t)) (hκ : 0 ≤ κ) (hmom : ∀ i t, ∫ y, y ^ 4 ∂ρ i t ≤
      3 + κ)
    (hs : ‖B * Bᵀ‖ ≤ s) (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b)
    (hc : c = (Fintype.card d / Fintype.card ι : ℝ)) (hδ : 0 < δ)
    (hlow : a * (1 - c * (m0a - δ)) < lam) (hup : lam < b * (1 - c * (m0b + δ)))
    (hm : m ∈ Set.Icc m0b m0a) (hm1 : m ∈ Set.Icc (0 : ℝ) 1) (hgap : m0a - m0b ≤ (b - a) / a) :
    ∫ z, |𝔤[d, (Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (B *ᵥ z i) (B *ᵥ z i), lam] - m|
        ∂Measure.pi (fun i => Measure.pi (ρ i)) ≤
      lam * √(Fintype.card ι * 1 ^ 2 / (lam ^ 2 * Fintype.card d ^ 2) +
        (1 / lam ^ 2 * (1 + Fintype.card d / Fintype.card ι * (s ^ 2 / lam ^ 2)) *
          (√((s ^ 2 + (2 + κ) * Fintype.card d * s ^ 2 / Fintype.card d ^ 2) *
              (3 / lam ^ 2 * (((2 + κ) * Fintype.card d * s ^ 2 + s ^ 2) / Fintype.card ι ^ 2 +
                s ^ 2 / Fintype.card ι))) + s / Fintype.card d)) ^ 2) +
      ((b - a) / a + (1 + 1 / δ) *
        (|𝔤[d, B * Bᵀ, a] - m0a| + |𝔤[d, B * Bᵀ, b] - m0b|)) := by
  have hb := ha.trans_le hab
  have hS : (B * Bᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose B
  obtain ⟨ν, hν, hνeq, hint⟩ :=
    integral_abs_trace_resolvent_sub_le h1 h2 h4 hκ hmom hs hlam
  rw [← hc] at hνeq
  have hg := hS.trace_mul_inv_add_smul_one_div_card_mem_Icc hν
  have hanti : AntitoneOn (fun x => 𝔤[d, B * Bᵀ, x]) (Set.Ioi 0) := fun x hx y hy hxy =>
    div_le_div_of_nonneg_right (hS.antitoneOn_trace_mul_inv_add_smul_one hx hy hxy)
      (Nat.cast_nonneg _)
  have hstab := abs_selfConsistent_sub_le hanti (hc ▸ by positivity) hlam hν hg ha hab hδ hνeq
    hlow hup hm hm1 hgap
  refine le_trans ?_ (add_le_add hint hstab)
  have hi := integrable_trace_sample_resolvent B (Measure.pi fun i : ι => Measure.pi (ρ i)) hlam
  have hi1 := (hi.sub (integrable_const (𝔤[d, B * Bᵀ, ν]))).abs
  refine (integral_mono (hi.sub (integrable_const m)).abs
    (hi1.add (integrable_const |𝔤[d, B * Bᵀ, ν] - m|)) fun z => ?_).trans_eq ?_
  · exact abs_sub_le _ _ _
  · simp only [Pi.add_apply, Pi.sub_apply]
    rw [integral_add (by exact hi1) (integrable_const _), integral_const, probReal_univ, one_smul]

/-- Two points around `ν₀ = λ / (1 - c m₀(ν₀))`, with a margin `δ`, that trap the solutions of
the self-consistent equation. -/
private lemma exists_bracket {m0 : ℝ → ℝ} {c lam m : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hcm : c * m < 1) (hm : m = m0 (lam / (1 - c * m)))
    (hanti : ∀ a b, 0 < a → a ≤ b → m0 b ≤ m0 a) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b δ : ℝ, 0 < a ∧ a ≤ b ∧ 0 < δ ∧ (b - a) / a < ε ∧ m ∈ Set.Icc (m0 b) (m0 a) ∧
      a * (1 - c * (m0 a - δ)) < lam ∧ lam < b * (1 - c * (m0 b + δ)) := by
  have h1 : 0 < 1 - c * m := sub_pos.2 hcm
  set ν := lam / (1 - c * m) with hνdef
  have hν : 0 < ν := div_pos hlam h1
  have hνeq : ν * (1 - c * m) = lam := div_mul_cancel₀ _ h1.ne'
  set η := min (1 / 2) (ε / 8) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ ε / 8 := min_le_right _ _
  set a := ν * (1 - η) with hadef
  set b := ν * (1 + η) with hbdef
  have ha : 0 < a := mul_pos hν (by linarith)
  have haν : a ≤ ν := mul_le_of_le_one_right hν.le (by linarith)
  have hνb : ν ≤ b := le_mul_of_one_le_right hν.le (by linarith)
  have hgap : (b - a) / a < ε := by
    rw [div_lt_iff₀ ha, hadef, hbdef]
    nlinarith [mul_pos hν hε, mul_le_mul_of_nonneg_left hη2 hν.le,
      mul_le_mul_of_nonneg_left hη1 (mul_pos hν hε).le]
  have hma : m ≤ m0 a := hm.trans_le (hanti a ν ha haν)
  have hmb : m0 b ≤ m := (hanti ν b hν hνb).trans_eq hm.symm
  have haν' : a < ν := by rw [hadef]; exact mul_lt_of_lt_one_right hν (by linarith)
  have hνb' : ν < b := by rw [hbdef]; exact lt_mul_of_one_lt_right hν (by linarith)
  have hlow : a * (1 - c * (m0 a - 0)) < lam := by
    rw [sub_zero, ← hνeq]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hma hc.le) 1) ha.le) (mul_lt_mul_of_pos_right haν' h1)
  have hup : lam < b * (1 - c * (m0 b + 0)) := by
    rw [add_zero, ← hνeq]
    refine (mul_lt_mul_of_pos_right hνb' h1).trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hmb hc.le) 1) (hν.le.trans hνb))
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ),
      a * (1 - c * (m0 a - δ)) < lam ∧ lam < b * (1 - c * (m0 b + δ)) := by
    refine (Tendsto.eventually_lt_const hlow ?_).and (Tendsto.eventually_const_lt hup ?_)
    · exact (by fun_prop : Continuous fun δ : ℝ => a * (1 - c * (m0 a - δ))).tendsto 0
    · exact (by fun_prop : Continuous fun δ : ℝ => b * (1 - c * (m0 b + δ))).tendsto 0
  obtain ⟨δ, ⟨h2, h3⟩, hδ⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨a, b, δ, ha, haν.trans hνb, hδ, hgap, ⟨hmb, hma⟩, h2, h3⟩

/-- The finite-size bound of one population step vanishes in the proportional limit. -/
private lemma tendsto_population_step_bound {d ι : ℕ → Type*} [∀ k, Fintype (d k)]
    [∀ k, Fintype (ι k)] {κ s lam c : ℝ} (hc : 0 < c)
    (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 c)) :
    Tendsto (fun k => lam * √(Fintype.card (ι k) * 1 ^ 2 / (lam ^ 2 * Fintype.card (d k) ^ 2) +
      (1 / lam ^ 2 * (1 + Fintype.card (d k) / Fintype.card (ι k) * (s ^ 2 / lam ^ 2)) *
        (√((s ^ 2 + (2 + κ) * Fintype.card (d k) * s ^ 2 / Fintype.card (d k) ^ 2) *
            (3 / lam ^ 2 * (((2 + κ) * Fintype.card (d k) * s ^ 2 + s ^ 2) /
              Fintype.card (ι k) ^ 2 + s ^ 2 / Fintype.card (ι k)))) +
          s / Fintype.card (d k))) ^ 2)) atTop (𝓝 0) := by
  have hvd : Tendsto (fun k => (2 + κ) * Fintype.card (d k) * s ^ 2 /
      (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0) := by
    have h := (hratio.inv₀ hc.ne').mul
      ((tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop)
    rw [mul_zero] at h
    have h' := h.const_mul ((2 + κ) * s ^ 2)
    rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0, hratio.eventually (lt_mem_nhds hc)] with k hk hr
    have hn0 : (Fintype.card (ι k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    have hd0 : (Fintype.card (d k) : ℝ) ≠ 0 := fun h0 => by simp [h0] at hr
    simp only [Pi.inv_apply, Function.comp_apply]
    field_simp
  have h := (tendsto_resolvent_trace_bound (d := d) (ι := ι) (s := s) (lam := lam) (a := 1)
    (v := fun k => (2 + κ) * Fintype.card (d k) * s ^ 2) hc hn hratio hvd).sqrt.const_mul lam
  rwa [Real.sqrt_zero, mul_zero] at h

section Limit

variable {d τ ι : ℕ → Type*} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] [∀ k, Fintype (τ k)]
  [∀ k, Fintype (ι k)] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (μ k)] {B : ∀ k, Ω k → d k → τ k → ℝ}

/-- `g_{B Bᵀ}(ν)` for a random `B`. -/
local notation "𝔥[" k ", " ω ", " ν "]" =>
  𝔤[d k, Matrix.of (B k ω) * (Matrix.of (B k ω))ᵀ, ν]

private lemma measurable_norm_population (k : ℕ) (hB : Measurable (B k)) :
    Measurable fun ω => ‖Matrix.of (B k ω) * (Matrix.of (B k ω))ᵀ‖ := by
  have h : Continuous fun M : d k → τ k → ℝ => ‖Matrix.of M * (Matrix.of M)ᵀ‖ := by
    have : Continuous fun M : d k → τ k → ℝ => (Matrix.of M : Matrix (d k) (τ k) ℝ) :=
      continuous_id
    exact (this.matrix_mul this.matrix_transpose).norm
  exact h.measurable.comp hB

/-- The distance of `g_{B Bᵀ}(a)` to a constant is integrable. -/
private lemma integrable_abs_population_sub (k : ℕ) (hB : Measurable (B k)) {a : ℝ} (ha : 0 < a)
    (c : ℝ) : Integrable (fun ω => |𝔥[k, ω, a] - c|) (μ k) ∧
      Integrable (fun ω => 𝔥[k, ω, a]) (μ k) := by
  have hpsd (M : d k → τ k → ℝ) : (Matrix.of M * (Matrix.of M)ᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose (Matrix.of M)
  have h : Continuous fun M : d k → τ k → ℝ => 𝔤[d k, Matrix.of M * (Matrix.of M)ᵀ, a] := by
    have hM : Continuous fun M : d k → τ k → ℝ => (Matrix.of M : Matrix (d k) (τ k) ℝ) :=
      continuous_id
    have hMM := hM.matrix_mul hM.matrix_transpose
    exact ((hMM.matrix_mul (continuous_inv_add_smul_one hMM hpsd ha)).matrix_trace).div_const _
  have hint : Integrable (fun ω => 𝔥[k, ω, a]) (μ k) := by
    refine Integrable.of_bound (h.measurable.comp hB).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    have := (hpsd (B k ω)).trace_mul_inv_add_smul_one_div_card_mem_Icc ha
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  exact ⟨(hint.sub (integrable_const c)).abs, hint⟩

/-- A pointwise limit in mean of `g_{B Bᵀ}` lies in `[0, 1]`, is antitone and `ν m₀(ν)` is
monotone. -/
private lemma limit_population_properties (hB : ∀ k, Measurable (B k)) {m0 : ℝ → ℝ}
    (hm0 : ∀ ν, 0 < ν → Tendsto (fun k => ∫ ω, |𝔥[k, ω, ν] - m0 ν| ∂μ k) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    m0 b ≤ m0 a ∧ a * m0 a ≤ b * m0 b ∧ m0 a ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := ha.trans_le hab
  have hpsd (k : ℕ) (ω : Ω k) : (Matrix.of (B k ω) * (Matrix.of (B k ω))ᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose (Matrix.of (B k ω))
  have hlim {x : ℝ} (hx : 0 < x) :
      Tendsto (fun k => ∫ ω, 𝔥[k, ω, x] ∂μ k) atTop (𝓝 (m0 x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => ?_) (hm0 x hx))
    have h := (integrable_abs_population_sub (μ := μ) k (hB k) hx (m0 x)).2
    have e : ∫ ω, 𝔥[k, ω, x] ∂μ k - m0 x = ∫ ω, (𝔥[k, ω, x] - m0 x) ∂μ k := by
      rw [integral_sub h (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e]
    exact norm_integral_le_integral_norm _
  have hi {x : ℝ} (hx : 0 < x) (k : ℕ) :=
    (integrable_abs_population_sub (μ := μ) k (hB k) hx 0).2
  refine ⟨le_of_tendsto_of_tendsto' (hlim hb) (hlim ha) fun k => ?_,
    le_of_tendsto_of_tendsto' ((hlim ha).const_mul a) ((hlim hb).const_mul b) fun k => ?_,
    ge_of_tendsto' (hlim ha) fun k => ?_, le_of_tendsto' (hlim ha) fun k => ?_⟩
  · refine integral_mono (hi hb k) (hi ha k) fun ω => ?_
    exact div_le_div_of_nonneg_right
      ((hpsd k ω).antitoneOn_trace_mul_inv_add_smul_one ha hb hab) (Nat.cast_nonneg _)
  · simp only [← integral_const_mul]
    refine integral_mono ((hi ha k).const_mul a) ((hi hb k).const_mul b) fun ω => ?_
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((hpsd k ω).monotoneOn_mul_trace_mul_inv_add_smul_one ha hb hab) (Nat.cast_nonneg _)
  · exact integral_nonneg fun ω =>
      ((hpsd k ω).trace_mul_inv_add_smul_one_div_card_mem_Icc ha).1
  · exact (integral_mono (hi ha k) (integrable_const 1) fun ω =>
      ((hpsd k ω).trace_mul_inv_add_smul_one_div_card_mem_Icc ha).2).trans_eq (by simp)

/-- The mean distance of a function with values in `[0, 1]` to a number in `[0, 1]` is at most
`1`. -/
private lemma integral_abs_sub_le_one {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {g : α → ℝ} {m : ℝ} (hg : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) : ∫ z, |g z - m| ∂P ≤ 1 := by
  refine (integral_mono_of_nonneg (g := fun _ => 1) (ae_of_all _ fun z => abs_nonneg _)
    (integrable_const 1) (ae_of_all _ fun z => ?_)).trans_eq (by simp)
  rw [abs_le]
  exact ⟨by linarith [(hg z).1, hm.2], by linarith [(hg z).2, hm.1]⟩

variable {k : ℕ} in
/-- The one-step bound averaged over the population. -/
private lemma integral_population_le (hB : Measurable (B k)) {ρ : ι k → τ k → Measure ℝ}
    [∀ i t, IsProbabilityMeasure (ρ i t)] [Nonempty (d k)] [Nonempty (ι k)]
    {κ s lam a b δ m m0a m0b : ℝ} (h1 : ∀ i t, ∫ y, y ∂ρ i t = 0)
    (h2 : ∀ i t, ∫ y, y ^ 2 ∂ρ i t = 1) (h4 : ∀ i t, MemLp (fun y => y) 4 (ρ i t)) (hκ : 0 ≤ κ)
    (hmom : ∀ i t, ∫ y, y ^ 4 ∂ρ i t ≤ 3 + κ) (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b)
    (hδ : 0 < δ)
    (hlow : a * (1 - (Fintype.card (d k) / Fintype.card (ι k) : ℝ) * (m0a - δ)) < lam)
    (hup : lam < b * (1 - (Fintype.card (d k) / Fintype.card (ι k) : ℝ) * (m0b + δ)))
    (hm : m ∈ Set.Icc m0b m0a) (hm1 : m ∈ Set.Icc (0 : ℝ) 1) (hgap : m0a - m0b ≤ (b - a) / a) :
    ∫ ω, ∫ z, |𝔤[d k, (Fintype.card (ι k) : ℝ)⁻¹ •
          ∑ i, vecMulVec (Matrix.of (B k ω) *ᵥ z i) (Matrix.of (B k ω) *ᵥ z i), lam] - m|
        ∂(Measure.pi fun i => Measure.pi (ρ i)) ∂μ k ≤
      lam * √(Fintype.card (ι k) * 1 ^ 2 / (lam ^ 2 * Fintype.card (d k) ^ 2) +
        (1 / lam ^ 2 * (1 + Fintype.card (d k) / Fintype.card (ι k) * (s ^ 2 / lam ^ 2)) *
          (√((s ^ 2 + (2 + κ) * Fintype.card (d k) * s ^ 2 / Fintype.card (d k) ^ 2) *
              (3 / lam ^ 2 * (((2 + κ) * Fintype.card (d k) * s ^ 2 + s ^ 2) /
                Fintype.card (ι k) ^ 2 + s ^ 2 / Fintype.card (ι k)))) +
            s / Fintype.card (d k))) ^ 2) + (b - a) / a +
      (1 + 1 / δ) * ((∫ ω, |𝔥[k, ω, a] - m0a| ∂μ k) + ∫ ω, |𝔥[k, ω, b] - m0b| ∂μ k) +
      (μ k).real {ω | s < ‖Matrix.of (B k ω) * (Matrix.of (B k ω))ᵀ‖} := by
  have hb := ha.trans_le hab
  set bad := {ω | s < ‖Matrix.of (B k ω) * (Matrix.of (B k ω))ᵀ‖} with hbad
  have hbadm : MeasurableSet bad := measurableSet_lt measurable_const
    (measurable_norm_population k hB)
  have hEa := (integrable_abs_population_sub (μ := μ) k hB ha m0a).1
  have hEb := (integrable_abs_population_sub (μ := μ) k hB hb m0b).1
  set bk := lam * √(Fintype.card (ι k) * 1 ^ 2 / (lam ^ 2 * Fintype.card (d k) ^ 2) +
    (1 / lam ^ 2 * (1 + Fintype.card (d k) / Fintype.card (ι k) * (s ^ 2 / lam ^ 2)) *
      (√((s ^ 2 + (2 + κ) * Fintype.card (d k) * s ^ 2 / Fintype.card (d k) ^ 2) *
          (3 / lam ^ 2 * (((2 + κ) * Fintype.card (d k) * s ^ 2 + s ^ 2) /
            Fintype.card (ι k) ^ 2 + s ^ 2 / Fintype.card (ι k)))) +
        s / Fintype.card (d k))) ^ 2) with hbk
  have hbk0 : 0 ≤ bk := mul_nonneg hlam.le (Real.sqrt_nonneg _)
  clear_value bk
  have hind : Integrable (bad.indicator (1 : Ω k → ℝ)) (μ k) :=
    (integrable_const (1 : ℝ)).indicator hbadm
  have hrhs : Integrable (fun ω => bk + ((b - a) / a + (1 + 1 / δ) *
      (|𝔥[k, ω, a] - m0a| + |𝔥[k, ω, b] - m0b|)) + bad.indicator 1 ω) (μ k) :=
    ((integrable_const bk).add ((integrable_const _).add ((hEa.add hEb).const_mul _))).add hind
  refine le_trans (integral_mono_of_nonneg (g := fun ω => bk + ((b - a) / a + (1 + 1 / δ) *
      (|𝔥[k, ω, a] - m0a| + |𝔥[k, ω, b] - m0b|)) + bad.indicator 1 ω)
    (ae_of_all _ fun ω => integral_nonneg fun z => abs_nonneg _) hrhs (ae_of_all _ fun ω => ?_)) ?_
  · beta_reduce
    by_cases hω : ω ∈ bad
    · have hK (z : ι k → τ k → ℝ) := (posSemidef_smul_sum_vecMulVec (d := d k)
        (c := (Fintype.card (ι k) : ℝ)⁻¹) (by positivity) fun i =>
          Matrix.of (B k ω) *ᵥ z i).trace_mul_inv_add_smul_one_div_card_mem_Icc hlam
      have h : ∫ z, |𝔤[d k, (Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec
            (Matrix.of (B k ω) *ᵥ z i) (Matrix.of (B k ω) *ᵥ z i), lam] - m|
          ∂(Measure.pi fun i => Measure.pi (ρ i)) ≤ 1 := integral_abs_sub_le_one hK hm1
      rw [Set.indicator_of_mem hω, Pi.one_apply]
      have hrest : 0 ≤ (b - a) / a + (1 + 1 / δ) *
          (|𝔥[k, ω, a] - m0a| + |𝔥[k, ω, b] - m0b|) :=
        add_nonneg (div_nonneg (sub_nonneg.2 hab) ha.le)
          (mul_nonneg (add_nonneg zero_le_one (one_div_pos.2 hδ).le)
            (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero, hbk]
      exact integral_abs_sub_limit_le h1 h2 h4 hκ hmom (not_lt.1 hω) hlam ha hab
        rfl hδ hlow hup hm hm1 hgap
  · rw [integral_add (by exact ((integrable_const bk).add
        ((integrable_const _).add ((hEa.add hEb).const_mul _))))
      hind, integral_add (integrable_const bk)
      (by exact (integrable_const _).add ((hEa.add hEb).const_mul _)),
      integral_add (integrable_const _) (by exact (hEa.add hEb).const_mul _), integral_const_mul,
      integral_add hEa hEb, integral_indicator_one hbadm]
    simp only [integral_const, probReal_univ, one_smul, hbk, hbad, add_assoc, le_refl]

/-- **A sample covariance matrix with a random population** (Silverstein and Bai 1995 for a
deterministic population). Let `g_{B Bᵀ}(ν) → m₀(ν)` in mean for all `ν > 0`, `‖B Bᵀ‖ ≤ s` with
probability tending to one and `d / n → c > 0`. If `c m < 1` and `m = m₀(λ / (1 - c m))`, then
`g_K(λ) → m` in mean. -/
theorem tendsto_integral_abs_trace_resolvent_sub_of_random_population
    {ρ : ∀ k, ι k → τ k → Measure ℝ}
    [∀ k i t, IsProbabilityMeasure (ρ k i t)] {κ s lam c m : ℝ} {m0 : ℝ → ℝ}
    (h1 : ∀ k i t, ∫ y, y ∂ρ k i t = 0) (h2 : ∀ k i t, ∫ y, y ^ 2 ∂ρ k i t = 1)
    (h4 : ∀ k i t, MemLp (fun y => y) 4 (ρ k i t)) (hκ : 0 ≤ κ)
    (hmom : ∀ k i t, ∫ y, y ^ 4 ∂ρ k i t ≤ 3 + κ) (hB : ∀ k, Measurable (B k))
    (hm0 : ∀ ν, 0 < ν → Tendsto (fun k => ∫ ω, |𝔥[k, ω, ν] - m0 ν| ∂μ k) atTop (𝓝 0))
    (hs : Tendsto (fun k => (μ k).real {ω | s < ‖Matrix.of (B k ω) * (Matrix.of (B k ω))ᵀ‖})
      atTop (𝓝 0))
    (hlam : 0 < lam) (hc : 0 < c) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 c))
    (hcm : c * m < 1) (hm : m = m0 (lam / (1 - c * m))) :
    Tendsto (fun k => ∫ ω, ∫ z, |𝔤[d k, (Fintype.card (ι k) : ℝ)⁻¹ •
          ∑ i, vecMulVec (Matrix.of (B k ω) *ᵥ z i) (Matrix.of (B k ω) *ᵥ z i), lam] - m|
        ∂(Measure.pi fun i => Measure.pi (ρ k i)) ∂μ k) atTop (𝓝 0) := by
  have hprop := fun a b (ha : 0 < a) (hab : a ≤ b) =>
    limit_population_properties (μ := μ) hB hm0 ha hab
  have hm1 : m ∈ Set.Icc (0 : ℝ) 1 := by
    have h := div_pos hlam (sub_pos.2 hcm)
    exact hm ▸ (hprop _ _ h le_rfl).2.2
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨a, b, δ, ha, hab, hδ, hgap, hmab, hlow, hup⟩ :=
    exists_bracket hc hlam hcm hm (fun a b ha hab => (hprop a b ha hab).1)
      (show 0 < ε / 2 by positivity)
  have hb := ha.trans_le hab
  have hgap' : m0 a - m0 b ≤ (b - a) / a := by
    obtain ⟨-, h, -⟩ := hprop a b ha hab
    have hb1 := (hprop b b hb le_rfl).2.2
    rw [le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left hb1.2 (sub_nonneg.2 hab)]
  have hbound := tendsto_population_step_bound (d := d) (κ := κ) (s := s) (lam := lam) hc hn hratio
  have herr := (((hm0 a ha).add (hm0 b hb)).const_mul (1 + 1 / δ)).add hs
  simp only [add_zero, mul_zero] at herr
  have hsum := hbound.add herr
  rw [add_zero] at hsum
  filter_upwards [hsum.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)),
    hn.eventually_gt_atTop 0, hratio.eventually (lt_mem_nhds hc),
    (hratio.mul_const (m0 a - δ)).eventually
      (show ∀ᶠ x in 𝓝 (c * (m0 a - δ)), a * (1 - x) < lam from
        Tendsto.eventually_lt_const hlow
          ((by fun_prop : Continuous fun x : ℝ => a * (1 - x)).tendsto _)),
    (hratio.mul_const (m0 b + δ)).eventually
      (show ∀ᶠ x in 𝓝 (c * (m0 b + δ)), lam < b * (1 - x) from
        Tendsto.eventually_const_lt hup
          ((by fun_prop : Continuous fun x : ℝ => b * (1 - x)).tendsto _))]
    with k hsmall hk hr hlow' hup'
  have : Nonempty (ι k) := Fintype.card_pos_iff.1 hk
  have : Nonempty (d k) := by
    refine Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => ?_)
    simp [h] at hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω =>
    integral_nonneg fun z => abs_nonneg _)]
  refine lt_of_le_of_lt (integral_population_le (s := s) (hB k) (h1 k) (h2 k) (h4 k) hκ
    (hmom k) hlam ha
    hab hδ hlow' hup' hmab hm1 hgap') ?_
  linarith [hsmall]

end Limit

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ConstantSum
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Probability.Moments.MarcinkiewiczZygmund

/-!
# Even moments of the average of independent centred vectors

An average of `n` independent centred vectors whose moments of order `2k` are at most `M` has
moment of order `2k` at most `(4k)^k M / n^k`, by the Marcinkiewicz–Zygmund inequality. For random
matrices the fourth moment bound is stated in the operator norm: an empirical kernel of `n`
independent units concentrates at rate `n⁻²` in `E ‖·‖⁴`.

## Main results

* `MeasureTheory.integral_norm_average_pow_le`
* `MeasureTheory.integral_iid_average_sub_pow_four_le`: the i.i.d. real case, centred at the mean.
* `Matrix.integral_l2OpNorm_average_sub_pow_four_le`
-/

public section

open scoped ENNReal

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace MeasureTheory

variable {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {X : ι → Ω → E} {M : ℝ}

/-- **The moment of order `2k` of an average of independent centred vectors** is at most
`(4k)^k M / n^k`. -/
theorem integral_norm_average_pow_le [Nonempty ι] {k : ℕ} (hk : k ≠ 0) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hmem : ∀ i, MemLp (X i) (2 * k) μ)
    (hM : ∀ i, ∫ ω, ‖X i ω‖ ^ (2 * k) ∂μ ≤ M) :
    Integrable (fun ω => ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, X i ω‖ ^ (2 * k)) μ ∧
      ∫ ω, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, X i ω‖ ^ (2 * k) ∂μ ≤
        (4 * k) ^ k * M / (Fintype.card ι : ℝ) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.succ_pred hk).symm⟩
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have h2k : (2 * ((j + 1 : ℕ) : ENNReal)) = ((2 * (j + 1) : ℕ) : ENNReal) := by push_cast; ring
  have hsum : MemLp (fun ω => ∑ i, X i ω) (2 * (j + 1 : ℕ)) μ :=
    memLp_finsetSum _ fun i _ => hmem i
  have hint (i : ι) : Integrable (fun ω => ‖X i ω‖ ^ (2 * (j + 1))) μ :=
    (h2k ▸ hmem i).integrable_norm_pow (Nat.mul_ne_zero two_ne_zero j.succ_ne_zero)
  have hsq (ω : Ω) : (∑ i, ‖X i ω‖ ^ 2) ^ (j + 1) ≤ n ^ j * ∑ i, ‖X i ω‖ ^ (2 * (j + 1)) := by
    have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun i => ‖X i ω‖ ^ 2)
      (fun i _ => sq_nonneg _) j
    rw [Finset.card_univ, ← hn, div_le_iff₀' (pow_pos hn0 _)] at h
    simpa only [← pow_mul] using h
  have hmz := TauCeti.Probability.integral_norm_sum_pow_le_pow_mul_integral hind Finset.univ
    (fun i _ => hmean i) (j + 1) (fun i _ => hmem i)
  have hbound : ∫ ω, (∑ i, ‖X i ω‖ ^ 2) ^ (j + 1) ∂μ ≤ n ^ (j + 1) * M := by
    refine (integral_mono_of_nonneg (.of_forall fun ω => by positivity)
      ((integrable_finsetSum _ fun i _ => hint i).const_mul (n ^ j)) (.of_forall hsq)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i, pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => hM i).trans_eq ?_)
      (pow_nonneg hn0.le _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
  have hnorm (ω : Ω) : ‖n⁻¹ • ∑ i, X i ω‖ ^ (2 * (j + 1)) =
      n⁻¹ ^ (2 * (j + 1)) * ‖∑ i, X i ω‖ ^ (2 * (j + 1)) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn0.le), mul_pow]
  simp only [hnorm]
  refine ⟨((h2k ▸ hsum).integrable_norm_pow
    (Nat.mul_ne_zero two_ne_zero j.succ_ne_zero)).const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hmz.trans (mul_le_mul_of_nonneg_left hbound (by positivity)))
    (by positivity)).trans_eq ?_
  rw [pow_mul, inv_pow, inv_pow, ← pow_mul, two_mul, pow_add]
  field_simp

/-- **The fourth moment of an i.i.d. average about its mean**: for `f ∈ L⁴(ν)`,
`E (N⁻¹ ∑ⱼ f(uⱼ) - E f)⁴ ≤ 64 E (f - E f)⁴ / N²`. -/
theorem integral_iid_average_sub_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : MemLp f 4 ν) {N : ℕ} (hN : 0 < N) :
    ∫ u, ((∑ j : Fin N, f (u j)) / (N : ℝ) - ∫ x, f x ∂ν) ^ 4 ∂(Measure.pi fun _ : Fin N => ν)
      ≤ 64 * (∫ x, (f x - ∫ y, f y ∂ν) ^ 4 ∂ν) / (N : ℝ) ^ 2 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  set F := ∫ x, f x ∂ν with hF
  set X : Fin N → (Fin N → Ω) → ℝ := fun j u => f (u j) - F with hX
  have hc : MemLp (fun x => f x - F) 4 ν := hf.sub (memLp_const _)
  have hXm : ∀ j, MemLp (X j) 4 (Measure.pi fun _ : Fin N => ν) := fun j =>
    hc.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => ν) j)
  have hind : iIndepFun X (Measure.pi fun _ : Fin N => ν) :=
    iIndepFun_pi fun _ => hc.aestronglyMeasurable.aemeasurable
  have hfi : Integrable f ν := hf.integrable (by norm_num)
  have hmean : ∀ j, ∫ u, X j u ∂(Measure.pi fun _ : Fin N => ν) = 0 := fun j => by
    rw [hX, integral_comp_eval (μ := fun _ : Fin N => ν) (i := j)
      (f := fun x => f x - F) hc.aestronglyMeasurable,
      integral_sub hfi (integrable_const F), integral_const, ← hF]
    simp
  have h := (integral_norm_average_pow_le (k := 2) two_ne_zero hind hmean
    (M := ∫ x, (f x - F) ^ 4 ∂ν) (fun j => by
      have e : (2 * ((2 : ℕ) : ℝ≥0∞)) = 4 := by norm_num
      exact e ▸ hXm j) (fun j => le_of_eq ?_)).2
  · refine (le_of_eq (integral_congr_ae (.of_forall fun u => ?_))).trans (h.trans_eq ?_)
    · have hN' : (N : ℝ) ≠ 0 := by positivity
      have e : (N : ℝ)⁻¹ * ∑ j, (f (u j) - F) = (∑ j, f (u j)) / N - F := by
        rw [Finset.inv_natCast_mul_sum_sub_const (Finset.card_fin N) hN', div_eq_inv_mul]
      simp only [hX, smul_eq_mul, Fintype.card_fin, Real.norm_eq_abs, e,
        Even.pow_abs (show Even (2 * 2) by decide)]
    · rw [Fintype.card_fin]
      push_cast
      ring
  · simp_rw [hX, Real.norm_eq_abs, Even.pow_abs (show Even (2 * 2) by decide)]
    exact integral_comp_eval (μ := fun _ : Fin N => ν) (i := j) (f := fun x => (f x - F) ^ 4)
      ((hc.aestronglyMeasurable.aemeasurable.pow_const 4).aestronglyMeasurable)

end MeasureTheory

namespace Matrix

variable {Ω ι m : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
  [Fintype m] [DecidableEq m]

/-- **An average of independent random matrices concentrates in operator norm.** If each `V i` has
mean `S₀` and `E ‖V i - S₀‖_F⁴ ≤ M`, then `E ‖n⁻¹ ∑ᵢ V i - S₀‖⁴ ≤ 64 M / n²`. -/
theorem integral_l2OpNorm_average_sub_pow_four_le [Nonempty ι] {V : ι → Ω → m → m → ℝ}
    {S₀ : Matrix m m ℝ} {M : ℝ} (hind : iIndepFun V μ) (hm : ∀ i, Measurable (V i))
    (hmean : ∀ i a b, ∫ ω, V i ω a b ∂μ = S₀ a b)
    (hmem : ∀ i a b, MemLp (fun ω => V i ω a b) 4 μ)
    (hM : ∀ i, ∫ ω, (∑ p : m × m, (V i ω p.1 p.2 - S₀ p.1 p.2) ^ 2) ^ 2 ∂μ ≤ M) :
    Integrable (fun ω => ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, of (V i ω) - S₀‖ ^ 4) μ ∧
      ∫ ω, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, of (V i ω) - S₀‖ ^ 4 ∂μ ≤
        64 * M / (Fintype.card ι : ℝ) ^ 2 := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact_mod_cast Fintype.card_ne_zero
  set g : (m → m → ℝ) → EuclideanSpace ℝ (m × m) :=
    fun v => WithLp.toLp 2 fun p => v p.1 p.2 - S₀ p.1 p.2 with hg
  have hgm : Measurable g := by rw [hg]; fun_prop
  have hXmem (i : ι) : MemLp (fun ω => g (V i ω)) 4 μ :=
    MemLp.of_eval_piLp fun p => by simpa [hg] using! (hmem i p.1 p.2).sub (memLp_const _)
  have hX0 (i : ι) : ∫ ω, g (V i ω) ∂μ = 0 := by
    ext p
    have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : m × m => ℝ) p).integral_comp_comm
      ((hXmem i).integrable (by norm_num))
    simp only [PiLp.proj_apply] at h
    rw [← h]
    simp only [hg, PiLp.zero_apply]
    rw [integral_sub ((hmem i p.1 p.2).integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul, hmean, sub_self]
  have hXM (i : ι) : ∫ ω, ‖g (V i ω)‖ ^ 4 ∂μ ≤ M := by
    refine le_of_eq_of_le (integral_congr_ae (.of_forall fun ω => ?_)) (hM i)
    change ‖g (V i ω)‖ ^ (2 * 2) = _
    rw [pow_mul, EuclideanSpace.real_norm_sq_eq]
  have key := integral_norm_average_pow_le (X := fun i ω => g (V i ω)) (M := M) two_ne_zero
    (hind.comp (fun _ => g) fun _ => hgm) hX0 (fun i => by exact_mod_cast hXmem i) hXM
  norm_num only at key
  have hle (ω : Ω) : ‖n⁻¹ • ∑ i, of (V i ω) - S₀‖ ^ 4 ≤ ‖n⁻¹ • ∑ i, g (V i ω)‖ ^ 4 := by
    have h2 : ‖n⁻¹ • ∑ i, of (V i ω) - S₀‖ ^ 2 ≤ ‖n⁻¹ • ∑ i, g (V i ω)‖ ^ 2 := by
      refine (l2_opNorm_sq_le_sum_sum_norm_sq _).trans_eq ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply]
      simp only [hg, Matrix.of_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_sub, ← hn]
      rw [inv_mul_cancel_left₀ hn0]
    calc ‖n⁻¹ • ∑ i, of (V i ω) - S₀‖ ^ 4 = (‖n⁻¹ • ∑ i, of (V i ω) - S₀‖ ^ 2) ^ 2 := by ring
      _ ≤ (‖n⁻¹ • ∑ i, g (V i ω)‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ = _ := by ring
  have hF : AEStronglyMeasurable (fun ω => ‖n⁻¹ • ∑ i, of (V i ω) - S₀‖ ^ 4) μ := by
    have hG : Continuous fun v : ι → m → m → ℝ => ‖n⁻¹ • ∑ i, of (v i) - S₀‖ ^ 4 := by
      have (i : ι) : Continuous fun v : ι → m → m → ℝ => of (v i) := continuous_apply i
      fun_prop
    exact hG.comp_aestronglyMeasurable (Measurable.of_eval hm).aestronglyMeasurable
  have hi : Integrable (fun ω => ‖n⁻¹ • ∑ i, of (V i ω) - S₀‖ ^ 4) μ :=
    key.1.mono' hF (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact hle ω)
  exact ⟨hi, (integral_mono hi key.1 hle).trans key.2⟩

end Matrix

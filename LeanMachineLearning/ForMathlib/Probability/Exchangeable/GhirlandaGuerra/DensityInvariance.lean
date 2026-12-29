/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.CGFGaussianPoint
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDensityDerivative
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiResample
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Invariance of the overlaps under changes of density

## Main declarations

* `ProbabilityTheory.GhirlandaGuerra.integral_mul_sum_sub_eq_zero`: the Ghirlanda–Guerra identities,
  summed over the replicas.
* `ProbabilityTheory.GhirlandaGuerra.integral_compProd_mul_exp_sub_mul_cgf`: Theorem 2.18 for an
  average over an infinite sample.
* `ProbabilityTheory.GhirlandaGuerra.integral_eq_integral_exp_div`: Theorem 2.18.

## Proof

Multiply all `f j` by `t ∈ [0, 1]`.  The derivative in `t` of the right side is an average over one
more replica, with the factor `∑_{l < n} F_l - n F_n`.  At `t = 0` all derivatives vanish by the
identities.  The `k`-th derivative is at most `C (n + k)! L ^ k`, so the right side does not depend
on `t`.  The analytic part is in `ForMathlib/Probability/Gibbs/ReplicaDensityDerivative.lean`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.5, Theorem 2.18.
-/

@[expose] public section

open MeasureTheory Function Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]

/-- **The identities, summed over the replicas.**  Let `f 0, …, f (n - 1)` be bounded functions, and
let `F_l = ∑_j f j (R j l)` be the energy of replica `l`, where for `j = l` the term is replaced by
the average of `f j (R 0 1)`, Eqs. (2.124), (2.125).  For every bounded function `Ψ` of the entries
of the first `m ≥ n` replicas, the average of `Ψ * (∑_{l < m} F_l - m * F_m)` vanishes. -/
theorem GhirlandaGuerra.integral_mul_sum_sub_eq_zero {μ : Measure (ℕ → ℕ → E)}
    [IsProbabilityMeasure μ]
    (h : GhirlandaGuerra μ) {n m : ℕ} (hnm : n ≤ m) {f : Fin n → E → ℝ}
    (hf : ∀ j, Measurable (f j)) {L : ℝ} (hL : ∀ j x, |f j x| ≤ L)
    {Ψ : ({p : Fin m × Fin m // p.1 ≠ p.2} → E) → ℝ} (hΨ : Measurable Ψ) {C : ℝ}
    (hC : ∀ x, |Ψ x| ≤ C) :
    ∫ R, Ψ offDiag[m, R] * ((∑ l ∈ range m, ∑ j : Fin n,
        if (j : ℕ) = l then ∫ S, f j (S 0 1) ∂μ else f j (R j l)) -
          m * ∑ j : Fin n, f j (R j m)) ∂μ = 0 := by
  have hint : ∀ (j : Fin n) (l : ℕ), Integrable (fun R => Ψ offDiag[m, R] * f j (R j l)) μ :=
    fun j l => .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (C * L) (ae_of_all _
      fun R => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC _) (hL _ _) (abs_nonneg _) ((abs_nonneg _).trans (hC offDiag[m, R])))
  have hΨi : Integrable (fun R => Ψ offDiag[m, R]) μ :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) C (ae_of_all _ fun R => hC _)
  have hite : ∀ (j : Fin n) (l : ℕ), Integrable (fun R => Ψ offDiag[m, R] *
      if (j : ℕ) = l then ∫ S, f j (S 0 1) ∂μ else f j (R j l)) μ := fun j l => by
    by_cases hj : (j : ℕ) = l
    · simpa [hj] using hΨi.mul_const _
    · simpa [hj] using hint j l
  have key : ∀ j : Fin n, (m : ℝ) * ∫ R, Ψ offDiag[m, R] * f j (R j m) ∂μ =
      ∑ l ∈ range m, ∫ R, Ψ offDiag[m, R] *
        (if (j : ℕ) = l then ∫ S, f j (S 0 1) ∂μ else f j (R j l)) ∂μ := fun j => by
    have := ghirlandaGuerra_iff_integral_mul.1 h m (j.castLE hnm) Ψ (f j) hΨ (hf j) ⟨C, hC⟩
      ⟨L, hL j⟩
    rw [Fin.val_castLE] at this
    rw [this, ← Fin.sum_univ_eq_sum_range (fun l => ∫ R, Ψ offDiag[m, R] *
      (if (j : ℕ) = l then ∫ S, f j (S 0 1) ∂μ else f j (R j l)) ∂μ),
      ← add_sum_erase _ _ (mem_univ (j.castLE hnm))]
    congr 1
    · simp [integral_mul_const]
    · refine sum_congr rfl fun l hl => ?_
      have : (j : ℕ) ≠ l := fun hjl => ne_of_mem_erase hl (Fin.ext hjl.symm)
      simp [this]
  simp only [mul_sub, mul_sum]
  rw [integral_sub, integral_finsetSum, integral_finsetSum]
  · rw [sum_congr rfl fun l _ => integral_finsetSum _ fun j _ => hite j l, sum_comm, sub_eq_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [← key, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun R => by ring)
  · exact fun j _ => ((hint j m).const_mul (m : ℝ)).congr (ae_of_all _ fun R => by ring)
  · exact fun l _ => integrable_finsetSum _ fun j _ => hite j l
  · exact integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ => hite j l
  · exact integrable_finsetSum _ fun j _ =>
      ((hint j m).const_mul (m : ℝ)).congr (ae_of_all _ fun R => by ring)

/-- The identity `GhirlandaGuerra.integral_mul_sum_sub_eq_zero` needs a bound for the weight only at
the entries off the diagonal of arrays. -/
private theorem GhirlandaGuerra.integral_mul_sum_sub_eq_zero_of_forall_offDiag
    {μ : Measure (ℕ → ℕ → E)} [IsProbabilityMeasure μ] (h : GhirlandaGuerra μ) {n m : ℕ}
    (hnm : n ≤ m) {f : Fin n → E → ℝ} (hf : ∀ j, Measurable (f j)) {L : ℝ}
    (hL : ∀ j x, |f j x| ≤ L) {Ψ : ({p : Fin m × Fin m // p.1 ≠ p.2} → E) → ℝ}
    (hΨ : Measurable Ψ) {C : ℝ} (hC : ∀ R : ℕ → ℕ → E, |Ψ offDiag[m, R]| ≤ C) :
    ∫ R, Ψ offDiag[m, R] * ((∑ l ∈ range m, ∑ j : Fin n,
      if (j : ℕ) = l then ∫ S, f j (S 0 1) ∂μ else f j (R j l)) -
        m * ∑ j : Fin n, f j (R j m)) ∂μ = 0 := by
  obtain ⟨R₀⟩ := nonempty_of_isProbabilityMeasure μ
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun R => ?_))
    (h.integral_mul_sum_sub_eq_zero hnm hf hL (Ψ := fun x => max (-C) (min (Ψ x) C))
      (by fun_prop) fun x => abs_le.2 ⟨le_max_left _ _,
        max_le (neg_le_self ((abs_nonneg _).trans (hC R₀))) (min_le_right _ _)⟩)
  have := abs_le.1 (hC R)
  simp only [min_eq_left this.2, max_eq_right this.1]

/-- The sum `∑ j, f j (K (σ (i j)) x)` is jointly measurable in the sample `σ` and the point `x`. -/
theorem measurable_uncurry_sum_comp {κ ι : Type*} [Fintype κ] {K : X → X → E}
    (hK : Measurable (uncurry K)) {f : κ → E → ℝ} (hf : ∀ j, Measurable (f j)) (i : κ → ι) :
    Measurable (uncurry fun (w : Ω × (ι → X)) x => ∑ j, f j (K (w.2 (i j)) x)) :=
  Finset.measurable_sum _ fun j _ => (hf j).comp (hK.comp
    (show Measurable fun p : (Ω × (ι → X)) × X => (p.1.2 (i j), p.2) by fun_prop))

/-- The energy of replica `l < m` is a function of the entries off the diagonal. -/
private theorem exists_measurable_sum_ite_eq_offDiag {n m : ℕ} (hnm : n ≤ m) {f : Fin n → E → ℝ}
    (hf : ∀ j, Measurable (f j)) (e : Fin n → ℝ) {l : ℕ} (hl : l < m) :
    ∃ g : ({p : Fin m × Fin m // p.1 ≠ p.2} → E) → ℝ, Measurable g ∧
      ∀ R : ℕ → ℕ → E, (∑ j : Fin n, if (j : ℕ) = l then e j else f j (R j l)) =
        g offDiag[m, R] := by
  refine ⟨fun x => ∑ j : Fin n, if h : (j : ℕ) = l then e j else
    f j (x ⟨(j.castLE hnm, ⟨l, hl⟩), fun h' => h (congrArg Fin.val h')⟩), ?_, fun R => ?_⟩
  · refine Finset.measurable_sum _ fun j _ => ?_
    by_cases h : (j : ℕ) = l
    · simp [h]
    · simp only [h, dite_false]
      exact (hf j).comp (measurable_pi_apply _)
  · refine sum_congr rfl fun j _ => ?_
    by_cases h : (j : ℕ) = l <;> simp [h]

/-- The weights of the successive derivatives: products of `Φ` with factors
`∑_{l < m} T l - m * T m`, `m = n, n + 1, …`. -/
private theorem exists_seq_mul_sum_sub {n : ℕ} {T : ℕ → (ℕ → ℕ → E) → ℝ} {B : ℝ}
    (hT : ∀ m l, n ≤ m → l < m → ∃ g : ({p : Fin m × Fin m // p.1 ≠ p.2} → E) → ℝ, Measurable g ∧
      ∀ R, T l R = g offDiag[m, R]) (hB : ∀ l R, |T l R| ≤ B)
    {Φ : ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → ℝ} (hΦ : Measurable Φ)
    {C : ℝ} (hC : ∀ x, |Φ x| ≤ C) :
    ∃ Ψ : ℕ → (ℕ → ℕ → E) → ℝ, (∀ R, Ψ 0 R = Φ offDiag[n, R]) ∧
      (∀ k R, Ψ (k + 1) R =
        Ψ k R * ((∑ l ∈ range (n + k), T l R) - (n + k : ℕ) * T (n + k) R)) ∧
      (∀ k, ∃ g : ({p : Fin (n + k) × Fin (n + k) // p.1 ≠ p.2} → E) → ℝ, Measurable g ∧
        ∀ R, Ψ k R = g offDiag[n + k, R]) ∧
      ∀ k R, |Ψ k R| ≤ C * (n + k).factorial * (2 * B) ^ k := by
  obtain ⟨Ψ, h0, hs⟩ : ∃ Ψ : ℕ → (ℕ → ℕ → E) → ℝ, (∀ R, Ψ 0 R = Φ offDiag[n, R]) ∧
      ∀ k R, Ψ (k + 1) R =
        Ψ k R * ((∑ l ∈ range (n + k), T l R) - (n + k : ℕ) * T (n + k) R) :=
    ⟨fun k => Nat.rec (fun R => Φ offDiag[n, R]) (fun k Ψ R => Ψ R *
      ((∑ l ∈ range (n + k), T l R) - (n + k : ℕ) * T (n + k) R)) k,
      fun R => rfl, fun k R => rfl⟩
  refine ⟨Ψ, h0, hs, fun k => ?_, fun k R => ?_⟩
  · induction k with
    | zero => exact ⟨Φ, hΦ, h0⟩
    | succ k ih =>
      obtain ⟨g, hg, hgR⟩ := ih
      choose! u hu huR using fun l (hl : l < n + k + 1) => hT (n + k + 1) l (by omega) hl
      refine ⟨fun x => g (fun p => x ⟨(p.val.1.castSucc, p.val.2.castSucc),
        fun h => p.property (Fin.castSucc_injective _ h)⟩) *
          ((∑ l ∈ range (n + k), u l x) - (n + k : ℕ) * u (n + k) x), ?_, fun R => ?_⟩
      · refine (hg.comp (by fun_prop)).mul (.sub (Finset.measurable_sum _ fun l hl => ?_) ?_)
        · exact hu l (by have := mem_range.1 hl; omega)
        · exact (hu (n + k) (by omega)).const_mul _
      · beta_reduce
        rw [hs, hgR, huR (n + k) (by omega), sum_congr rfl fun l hl =>
          huR l (by have := mem_range.1 hl; omega) R]
        rfl
  · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC offDiag[n, R])
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 R)
    induction k with
    | zero =>
      have : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
      simpa [h0] using (hC _).trans (le_mul_of_one_le_right hC0 this)
    | succ k ih =>
      have h1 : |(∑ l ∈ range (n + k), T l R) - (n + k : ℕ) * T (n + k) R| ≤
          (n + k + 1 : ℕ) * (2 * B) := by
        refine (abs_sub _ _).trans ?_
        have h2 : |∑ l ∈ range (n + k), T l R| ≤ (n + k : ℕ) * B :=
          (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun l _ => hB l R).trans
            (by simp))
        have h3 : |((n + k : ℕ) : ℝ) * T (n + k) R| ≤ (n + k : ℕ) * B := by
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hB _ _) (Nat.cast_nonneg _)
        push_cast at h2 h3 ⊢
        linarith
      rw [hs, abs_mul]
      refine (mul_le_mul ih h1 (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [← add_assoc, Nat.factorial_succ (n + k)]
      push_cast
      ring


variable {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure X}
  [∀ ω, IsProbabilityMeasure (G ω)] {K : X → X → E} {Λ : Measure (ℕ → ℕ → E)}

/-- One step of the differentiation: the average over a new point is the average over replica `m` of
the sample, so it is again an average over the sample. -/
private theorem integral_integral_mul_exp_eq_integral_mul_exp {κ : Kernel Ω (ℕ → X)}
    [IsMarkovKernel κ] (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G)
    (hK : Measurable (uncurry K)) {η : Kernel (Ω × (ℕ → X)) X} [IsMarkovKernel η]
    (hη : ∀ w, η w = G w.1) {F : Ω × (ℕ → X) → X → ℝ} (hF : Measurable (uncurry F)) {B : ℝ}
    (hFb : ∀ w x, |F w x| ≤ B) {T : ℕ → (ℕ → ℕ → E) → ℝ} {m : ℕ}
    (hT : ∀ l < m, ∃ g : ({p : Fin m × Fin m // p.1 ≠ p.2} → E) → ℝ, Measurable g ∧
      ∀ R, T l R = g offDiag[m, R]) (hTb : ∀ l R, |T l R| ≤ B)
    (hFT : ∀ w, F w (w.2 m) = T m fun l l' => K (w.2 l) (w.2 l'))
    (hFm : ∀ ω σ y, F (ω, update σ m y) = F (ω, σ)) {Ψ : (ℕ → ℕ → E) → ℝ}
    (hΨ : ∃ g : ({p : Fin m × Fin m // p.1 ≠ p.2} → E) → ℝ, Measurable g ∧
      ∀ R, Ψ R = g offDiag[m, R]) {D : ℝ} (hΨb : ∀ R, |Ψ R| ≤ D) (t : ℝ) :
    ∫ w, ∫ x, Ψ (fun l l' => K (w.2 l) (w.2 l')) *
        ((∑ l ∈ range m, T l fun l l' => K (w.2 l) (w.2 l')) - m * F w x) *
        Real.exp (t * ((∑ l ∈ range m, T l fun l l' => K (w.2 l) (w.2 l')) + F w x) -
          (m + 1) * cgf (F w) (η w) t) ∂η w ∂(P ⊗ₘ κ) =
      ∫ w, Ψ (fun l l' => K (w.2 l) (w.2 l')) *
        ((∑ l ∈ range m, T l fun l l' => K (w.2 l) (w.2 l')) -
          m * T m fun l l' => K (w.2 l) (w.2 l')) *
        Real.exp (t * (∑ l ∈ range (m + 1), T l fun l l' => K (w.2 l) (w.2 l')) -
          (m + 1) * cgf (F w) (η w) t) ∂(P ⊗ₘ κ) := by
  let arr : (ℕ → X) → ℕ → ℕ → E := fun σ l l' => K (σ l) (σ l')
  have harr : Measurable arr := measurable_array_of_uncurry hK
  let S : Ω × (ℕ → X) → ℝ := fun w => ∑ l ∈ range m, T l (arr w.2)
  have hfact : ∀ {u : (ℕ → ℕ → E) → ℝ}, (∃ g : ({p : Fin m × Fin m // p.1 ≠ p.2} → E) → ℝ,
      Measurable g ∧ ∀ R, u R = g offDiag[m, R]) →
      (Measurable fun w : Ω × (ℕ → X) => u (arr w.2)) ∧
        ∀ σ y, u (arr (update σ m y)) = u (arr σ) := fun {u} ⟨g, hg, hgR⟩ => by
    refine ⟨by simp only [hgR]; exact hg.comp (by fun_prop), fun σ y => ?_⟩
    rw [hgR, hgR]
    refine congrArg g (funext fun p => ?_)
    have h1 : (p.val.1 : ℕ) ≠ m := p.val.1.isLt.ne
    have h2 : (p.val.2 : ℕ) ≠ m := p.val.2.isLt.ne
    simp only [arr, update_of_ne h1, update_of_ne h2]
  have hSm : Measurable S := Finset.measurable_sum _ fun l hl => (hfact (hT l (mem_range.1 hl))).1
  have hSb : ∀ w, |S w| ≤ m * B := fun w =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun l _ => hTb l _).trans (by simp))
  have hsum : ∀ w x, |S w + F w x| ≤ ((m : ℝ) + 1) * B := fun w x =>
    (abs_add_le _ _).trans ((add_le_add (hSb w) (hFb w x)).trans_eq (by ring))
  have hdiff : ∀ w x, |S w - m * F w x| ≤ 2 * (m * B) := fun w x => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    linarith [hSb w, mul_le_mul_of_nonneg_left (hFb w x) (Nat.cast_nonneg (α := ℝ) m)]
  have hm : Measurable fun q : (Ω × (ℕ → X)) × X => Ψ (arr q.1.2) * (S q.1 - m * F q.1 q.2) *
      Real.exp (t * (S q.1 + F q.1 q.2) - ((m : ℝ) + 1) * cgf (F q.1) (η q.1) t) :=
    (((hfact hΨ).1.comp measurable_fst).mul ((hSm.comp measurable_fst).sub
      (hF.const_mul _))).mul (Real.measurable_exp.comp ((((hSm.comp measurable_fst).add
        hF).const_mul t).sub (((measurable_uncurry_cgf_kernel hF).of_uncurry_right.comp
          measurable_fst).const_mul _)))
  have key := integral_compProd_infinitePi_apply_coord (P := P) (X := fun _ : ℕ => X)
    (G := fun _ => G) hκ m hG
    (Φ := fun w x => Ψ (arr w.2) * (S w - m * F w x) *
      Real.exp (t * (S w + F w x) - ((m : ℝ) + 1) * cgf (F w) (η w) t))
    (fun ω σ y x => ?_) (.of_bound (hm.comp (show Measurable fun w : Ω × (ℕ → X) => (w, w.2 m) by
      fun_prop)).aestronglyMeasurable (D * (2 * (m * B)) * Real.exp (2 * (((m : ℝ) + 1) * B) * |t|))
        (ae_of_all _ fun w => ?_))
  · simp only [hη, sum_range_succ] at key ⊢
    simp only [hFT] at key
    exact key.symm
  · have hS' : S (ω, update σ m y) = S (ω, σ) :=
      sum_congr rfl fun l hl => (hfact (hT l (mem_range.1 hl))).2 σ y
    simp only [hFm, (hfact hΨ).2, hS', hη]
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
    have hD := (abs_nonneg _).trans (hΨb (arr w.2))
    exact mul_le_mul (mul_le_mul (hΨb _) (hdiff w _) (abs_nonneg _) hD)
      (exp_mul_sub_mul_cgf_le (hF.comp measurable_prodMk_left).aemeasurable (hFb w)
        (by positivity) (hsum w _) t)
      (Real.exp_nonneg _) (mul_nonneg hD ((abs_nonneg _).trans (hdiff w (w.2 m))))

/-- **Theorem 2.18 for an infinite sample and more replicas than functions.**  The average is taken
over `ω` and an infinite i.i.d. sample `σ` from `G ω`, `Φ` is a function of the first `m ≥ n`
replicas, and the normalization is written with the cumulant generating function
`log ∫ exp (∑_j f j (K (σ j) x)) G (dx)`. -/
theorem GhirlandaGuerra.integral_compProd_mul_exp_sub_mul_cgf {κ : Kernel Ω (ℕ → X)}
    [IsMarkovKernel κ] (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G)
    (hK : Measurable (uncurry K)) {η : Kernel (Ω × (ℕ → X)) X} [IsMarkovKernel η]
    (hη : ∀ w, η w = G w.1) [IsProbabilityMeasure Λ]
    (hΛ : (P ⊗ₘ κ).map (fun w l l' => K (w.2 l) (w.2 l')) = Λ) (h : GhirlandaGuerra Λ) {n m : ℕ}
    (hnm : n ≤ m) {f : Fin n → E → ℝ} (hf : ∀ j, Measurable (f j)) {L : ℝ} (hL : ∀ j x, |f j x| ≤ L)
    {Φ : ({p : Fin m × Fin m // p.1 ≠ p.2} → E) → ℝ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ x, |Φ x| ≤ C) :
    ∫ w, Φ (fun p => K (w.2 p.val.1) (w.2 p.val.2)) * Real.exp ((∑ l ∈ range m, ∑ j : Fin n,
        if (j : ℕ) = l then ∫ R, f j (R 0 1) ∂Λ else f j (K (w.2 j) (w.2 l))) -
          m * cgf (fun x => ∑ j : Fin n, f j (K (w.2 j) x)) (η w) 1) ∂(P ⊗ₘ κ) =
      ∫ R, Φ offDiag[m, R] ∂Λ := by
  let arr : (ℕ → X) → ℕ → ℕ → E := fun σ l l' => K (σ l) (σ l')
  have harr : Measurable arr := measurable_array_of_uncurry hK
  have hint : ∀ u : (ℕ → ℕ → E) → ℝ, Measurable u →
      ∫ w, u (arr w.2) ∂(P ⊗ₘ κ) = ∫ R, u R ∂Λ := fun u hu => by
    rw [← hΛ]
    exact (integral_map (harr.comp measurable_snd).aemeasurable hu.aestronglyMeasurable).symm
  let e : Fin n → ℝ := fun j => ∫ R, f j (R 0 1) ∂Λ
  let T : ℕ → (ℕ → ℕ → E) → ℝ := fun l R =>
    ∑ j : Fin n, if (j : ℕ) = l then e j else f j (R j l)
  have hT (m' l) (hm : m ≤ m') (hl : l < m') : ∃ g : ({p : Fin m' × Fin m' // p.1 ≠ p.2} → E) → ℝ,
      Measurable g ∧ ∀ R, T l R = g offDiag[m', R] :=
    exists_measurable_sum_ite_eq_offDiag (hnm.trans hm) hf e hl
  have hTb : ∀ l R, |T l R| ≤ n * L := fun l R => by
    refine (Finset.abs_sum_le_card_mul_of_abs_le (C := L) _ fun j => ?_).trans_eq (by simp)
    split_ifs
    exacts [abs_integral_le_of_forall_abs_le Λ fun R => hL j _, hL j _]
  have hTn : ∀ k R, T (m + k) R = ∑ j : Fin n, f j (R j (m + k)) := fun k R =>
    sum_congr rfl fun j _ => ite_eq_right (by omega)
  obtain ⟨Ψ, hΨ0, hΨs, hΨg, hΨb⟩ := exists_seq_mul_sum_sub hT hTb hΦ hC
  have hΨm : ∀ k, Measurable (Ψ k) := fun k => by
    obtain ⟨g, hg, hgR⟩ := hΨg k
    rw [funext hgR]
    exact hg.comp (by fun_prop)
  let F : Ω × (ℕ → X) → X → ℝ := fun w x => ∑ j : Fin n, f j (K (w.2 j) x)
  have hF : Measurable (uncurry F) := measurable_uncurry_sum_comp hK hf _
  have hFb : ∀ w x, |F w x| ≤ n * L := fun w x => by
    simpa using Finset.abs_sum_le_card_mul_of_abs_le _ fun j => hL j (K (w.2 j) x)
  have main := integral_mul_exp_sub_mul_cgf_eq_integral (M := P ⊗ₘ κ) (η := η) hF hFb (n := m)
    (S := fun k w => ∑ l ∈ range (m + k), T l (arr w.2)) (Ψ := fun k w => Ψ k (arr w.2)) (C := C)
    (fun k => Finset.measurable_sum _ fun l hl => ?_)
    (fun k w => (abs_sum_le_sum_abs _ _).trans
      ((sum_le_card_nsmul _ _ _ fun l _ => hTb l _).trans (by simp)))
    (fun k => (hΨm k).comp (harr.comp measurable_snd)) (fun k w => hΨb k _) (fun k t => ?_)
    fun k => ?_
  · simp only [hΨ0, add_zero, hint (fun R => Φ offDiag[m, R]) (by fun_prop)] at main
    exact main
  · obtain ⟨g, hg, hgR⟩ := hT (m + k) l (by omega) (mem_range.1 hl)
    simp only [hgR]
    exact hg.comp (by fun_prop)
  · refine (integral_integral_mul_exp_eq_integral_mul_exp hκ hG hK hη hF hFb
      (fun l hl => hT (m + k) l (by omega) hl) hTb (fun w => (hTn k (arr w.2)).symm)
      (fun ω σ y => funext fun x => sum_congr rfl fun j _ => ?_) (hΨg k) (hΨb k) t).trans ?_
    · simp only [update_of_ne (show (j : ℕ) ≠ m + k by omega)]
    · simp only [hΨs, add_assoc, arr]
  · -- the Ghirlanda–Guerra identities
    rw [hint _ (hΨm (k + 1))]
    obtain ⟨g, hg, hgR⟩ := hΨg k
    simp only [hΨs, hTn, hgR]
    exact h.integral_mul_sum_sub_eq_zero_of_forall_offDiag (by omega) hf hL hg
      fun R => hgR R ▸ hΨb k R

/-- The density `exp (∑_{l < n} F_l - n log ∫ exp F)` of the changed law is measurable. -/
theorem measurable_exp_sum_sub_mul_cgf (hK : Measurable (uncurry K))
    {η : Kernel (Ω × (ℕ → X)) X} [IsMarkovKernel η] {n : ℕ} {f : Fin n → E → ℝ}
    (hf : ∀ j, Measurable (f j)) (e : Fin n → ℝ) :
    Measurable fun w : Ω × (ℕ → X) => Real.exp ((∑ l ∈ range n, ∑ j : Fin n,
      if (j : ℕ) = l then e j else f j (K (w.2 j) (w.2 l))) -
        n * cgf (fun x => ∑ j : Fin n, f j (K (w.2 j) x)) (η w) 1) := by
  have hF := measurable_uncurry_sum_comp (Ω := Ω) hK hf (Fin.val : Fin n → ℕ)
  refine Real.measurable_exp.comp ((Finset.measurable_sum _ fun l _ =>
    Finset.measurable_sum _ fun j _ => ?_).sub
      ((measurable_uncurry_cgf_kernel hF).of_uncurry_right.const_mul _))
  by_cases hj : (j : ℕ) = l <;> simp only [hj, ite_true, ite_false]
  · exact measurable_const
  · exact (hf j).comp (hK.comp
      (show Measurable fun w : Ω × (ℕ → X) => (w.2 j, w.2 l) by fun_prop))

/-- The density `exp (∑_{l < n} F_l - n log ∫ exp F)` of the changed law is bounded. -/
theorem exp_sum_sub_mul_cgf_le {μ : Measure X} [IsProbabilityMeasure μ]
    (hK : Measurable (uncurry K)) {n : ℕ} {f : Fin n → E → ℝ} (hf : ∀ j, Measurable (f j))
    {L : ℝ} (hL : ∀ j x, |f j x| ≤ L) {e : Fin n → ℝ} (he : ∀ j, |e j| ≤ L) (σ : ℕ → X) :
    Real.exp ((∑ l ∈ range n, ∑ j : Fin n, if (j : ℕ) = l then e j else f j (K (σ j) (σ l))) -
      n * cgf (fun x => ∑ j : Fin n, f j (K (σ j) x)) μ 1) ≤ Real.exp (2 * (n * (n * L))) := by
  have hb : ∀ a : Fin n → ℝ, (∀ j, |a j| ≤ L) → |∑ j, a j| ≤ n * L := fun a ha =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ L fun j _ => ha j).trans (by simp))
  have h1 := exp_mul_sub_mul_cgf_le (μ := μ) (Y := fun x => ∑ j : Fin n, f j (K (σ j) x))
    (Finset.measurable_sum _ fun j _ => (hf j).comp (hK.comp
      (show Measurable fun x => (σ j, x) by fun_prop))).aemeasurable
    (fun x => hb _ fun j => hL j _) (Nat.cast_nonneg n)
    (s := ∑ l ∈ range n, ∑ j : Fin n, if (j : ℕ) = l then e j else f j (K (σ j) (σ l)))
    ((abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (n * L) fun l _ =>
      hb _ fun j => by split_ifs; exacts [he j, hL j _]).trans (by simp))) 1
  simpa using h1

/-- The density of the changed law, written as `exp (∑_{l < n} F_l) / (∫ exp F) ^ n`. -/
theorem exp_sum_sub_mul_cgf_eq_div {μ : Measure X} [IsProbabilityMeasure μ]
    (hK : Measurable (uncurry K)) {n : ℕ} {f : Fin n → E → ℝ} (hf : ∀ j, Measurable (f j))
    {L : ℝ} (hL : ∀ j x, |f j x| ≤ L) (e : Fin n → ℝ) (σ : ℕ → X) :
    Real.exp ((∑ l ∈ range n, ∑ j : Fin n, if (j : ℕ) = l then e j else f j (K (σ j) (σ l))) -
      n * cgf (fun x => ∑ j : Fin n, f j (K (σ j) x)) μ 1) =
      Real.exp (∑ l : Fin n, ∑ j : Fin n, if j = l then e j else f j (K (σ j) (σ l))) /
        (∫ x, Real.exp (∑ j : Fin n, f j (K (σ j) x)) ∂μ) ^ n := by
  have hF : Measurable fun x => ∑ j : Fin n, f j (K (σ j) x) :=
    Finset.measurable_sum _ fun j _ => (hf j).comp (hK.comp measurable_prodMk_left)
  have hi : Integrable (fun x => Real.exp (1 * ∑ j : Fin n, f j (K (σ j) x))) μ :=
    integrable_exp_mul_of_mem_Icc hF.aemeasurable (a := -(n * L)) (b := n * L) <|
      ae_of_all _ fun x => abs_le.1 (by
        simpa using Finset.abs_sum_le_card_mul_of_abs_le _ fun j => hL j (K (σ j) x))
  rw [Real.exp_sub, Real.exp_natCast_mul, exp_cgf hi, Finset.sum_range]
  simp only [mgf, one_mul, Fin.ext_iff]

/-- The density `exp (∑_{l < n} F_l) / (∫ exp F) ^ n` is a measurable function of `ω` and of the
first `n` points of the sample. -/
theorem measurable_exp_sum_div_integral_exp_pow
    (hG : Measurable G) (hK : Measurable (uncurry K)) {n : ℕ} {f : Fin n → E → ℝ}
    (hf : ∀ j, Measurable (f j)) (e : Fin n → ℝ) :
    Measurable fun p : Ω × (Fin n → X) =>
      Real.exp (∑ l, ∑ j, if j = l then e j else f j (K (p.2 j) (p.2 l))) /
        (∫ x, Real.exp (∑ j, f j (K (p.2 j) x)) ∂G p.1) ^ n := by
  let ν : Kernel (Ω × (Fin n → X)) X := ⟨fun p => G p.1, hG.comp measurable_fst⟩
  have hν : IsMarkovKernel ν := ⟨fun p => inferInstanceAs (IsProbabilityMeasure (G p.1))⟩
  have hZ : Measurable fun p : Ω × (Fin n → X) => ∫ x, Real.exp (∑ j, f j (K (p.2 j) x)) ∂G p.1 :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := ν)
      (f := fun p => Real.exp (∑ j, f j (K (p.1.2 j) p.2)))
      (Real.measurable_exp.comp
        (measurable_uncurry_sum_comp hK hf fun j => j)).stronglyMeasurable).measurable
  refine (Real.measurable_exp.comp (Finset.measurable_sum _ fun l _ =>
    Finset.measurable_sum _ fun j _ => ?_)).div (hZ.pow_const n)
  by_cases hj : j = l <;> simp only [hj, ite_true, ite_false]
  · exact measurable_const
  · exact (hf j).comp (hK.comp
      (show Measurable fun q : Ω × (Fin n → X) => (q.2 j, q.2 l) by fun_prop))

/-- An average over an infinite sample with the density `exp (∑_{l < n} F_l - n log ∫ exp F)` is an
integral over the first `n` points of the sample with the density
`exp (∑_{l < n} F_l) / (∫ exp F) ^ n`. -/
theorem integral_compProd_mul_exp_sum_sub_mul_cgf_eq {κ : Kernel Ω (ℕ → X)} [IsMarkovKernel κ]
    (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G)
    (hK : Measurable (uncurry K)) {η : Kernel (Ω × (ℕ → X)) X} (hη : ∀ w, η w = G w.1) {n : ℕ}
    {f : Fin n → E → ℝ} (hf : ∀ j, Measurable (f j)) {L : ℝ} (hL : ∀ j x, |f j x| ≤ L)
    {e : Fin n → ℝ} (he : ∀ j, |e j| ≤ L) {g : Ω → (Fin n → X) → ℝ} (hg : Measurable (uncurry g))
    {C : ℝ} (hC : ∀ ω σ, |g ω σ| ≤ C) :
    ∫ w, g w.1 (fun i => w.2 i) * Real.exp ((∑ l ∈ range n, ∑ j : Fin n,
        if (j : ℕ) = l then e j else f j (K (w.2 j) (w.2 l))) -
          n * cgf (fun x => ∑ j : Fin n, f j (K (w.2 j) x)) (η w) 1) ∂(P ⊗ₘ κ) =
      ∫ ω, ∫ σ, g ω σ * Real.exp (∑ l, ∑ j, if j = l then e j else f j (K (σ j) (σ l))) /
        (∫ x, Real.exp (∑ j, f j (K (σ j) x)) ∂G ω) ^ n ∂Measure.pi (fun _ : Fin n => G ω) ∂P := by
  simp only [hη, exp_sum_sub_mul_cgf_eq_div hK hf hL, ← mul_div_assoc]
  have hm : Measurable (uncurry fun ω (σ : Fin n → X) => g ω σ *
      Real.exp (∑ l, ∑ j, if j = l then e j else f j (K (σ j) (σ l))) /
        (∫ x, Real.exp (∑ j, f j (K (σ j) x)) ∂G ω) ^ n) := by
    simp only [mul_div_assoc]
    exact hg.mul (measurable_exp_sum_div_integral_exp_pow hG hK hf e)
  refine integral_compProd_infinitePi_prefix (P := P) hκ (n := n) (g := fun ω σ => g ω σ *
    Real.exp (∑ l, ∑ j, if j = l then e j else f j (K (σ j) (σ l))) /
      (∫ x, Real.exp (∑ j, f j (K (σ j) x)) ∂G ω) ^ n) hm.stronglyMeasurable
    (.of_bound (hm.comp (show Measurable fun w : Ω × (ℕ → X) => (w.1, fun i : Fin n => w.2 i) by
      fun_prop)).aestronglyMeasurable (C * Real.exp (2 * (n * (n * L)))) (ae_of_all _ fun w => ?_))
  have h1 := exp_sum_sub_mul_cgf_le (μ := G w.1) hK hf hL he w.2
  rw [exp_sum_sub_mul_cgf_eq_div hK hf hL] at h1
  rw [mul_div_assoc, norm_mul]
  refine mul_le_mul (hC _ _) ?_ (norm_nonneg _) ((abs_nonneg _).trans (hC w.1 fun i => w.2 i))
  rwa [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _)
    (pow_nonneg (integral_nonneg fun x => Real.exp_nonneg _) _))]

omit [∀ ω, IsProbabilityMeasure (G ω)] in
/-- The array of a sample from a random measure, as a function of `ω` and the sample. -/
theorem map_compProd_array_eq {κ : Kernel Ω (ℕ → X)} [IsMarkovKernel κ]
    (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) :
    (P ⊗ₘ κ).map (fun w l l' => K (w.2 l) (w.2 l')) = Λ := by
  have harr := measurable_array_of_uncurry (ι := ℕ) hK
  refine (Measure.map_map harr measurable_snd).symm.trans ?_
  rw [← Measure.snd, Measure.snd_compProd, hΛ]
  exact congrArg (fun c => (P.bind c).map fun (σ : ℕ → X) l l' => K (σ l) (σ l')) (funext hκ)

/-- **Theorem 2.18 (Panchenko): invariance under changes of density.**  Let `σ` be an i.i.d. sample
from the random measure `G`, and suppose that the law `Λ` of the array `R l l' = K (σ l) (σ l')`
satisfies the Ghirlanda–Guerra identities.  For bounded functions `f 0, …, f (n - 1)` let
`F x = ∑_j f j (K (σ j) x)`, and let `F_l` be `F (σ l)` with the term `j = l` replaced by the
average of `f l (R 0 1)`.  Then the average of a bounded function `Φ` of the entries off the
diagonal of the first `n` replicas does not change if it is multiplied by
`exp (∑_{l < n} F_l) / (∫ exp (F x) G (dx)) ^ n`.

The book has the scalar product of a Hilbert space as `K`.  No property of `K` is used. -/
theorem GhirlandaGuerra.integral_eq_integral_exp_div (hG : Measurable G)
    (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) {n : ℕ} {f : Fin n → E → ℝ}
    (hf : ∀ j, Measurable (f j)) {L : ℝ} (hL : ∀ j x, |f j x| ≤ L)
    {Φ : ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → ℝ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ x, |Φ x| ≤ C) :
    ∫ R, Φ offDiag[n, R] ∂Λ = ∫ ω, ∫ σ, Φ (fun p => K (σ p.val.1) (σ p.val.2)) *
      Real.exp (∑ l, ∑ j, if j = l then ∫ R, f j (R 0 1) ∂Λ else f j (K (σ j) (σ l))) /
        (∫ x, Real.exp (∑ j, f j (K (σ j) x)) ∂G ω) ^ n ∂Measure.pi (fun _ : Fin n => G ω) ∂P := by
  have hΛp := isProbabilityMeasure_of_eq_map_bind hG hΛ
  let κ : Kernel Ω (ℕ → X) :=
    ⟨fun ω => Measure.infinitePi fun _ : ℕ => G ω, Measure.measurable_infinitePi_const hG⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩
  let η : Kernel (Ω × (ℕ → X)) X := ⟨fun w => G w.1, hG.comp measurable_fst⟩
  have hη : IsMarkovKernel η := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (G w.1))⟩
  have he : ∀ j, |∫ R, f j (R 0 1) ∂Λ| ≤ L := fun j => by
    simpa using norm_integral_le_of_norm_le_const (μ := Λ) (f := fun R => f j (R 0 1)) (C := L)
      (ae_of_all _ fun R => hL j _)
  rw [← h.integral_compProd_mul_exp_sub_mul_cgf (κ := κ) (fun ω => rfl) hG hK (η := η)
    (fun w => rfl) (map_compProd_array_eq (fun ω => rfl) hK hΛ) le_rfl hf hL hΦ hC]
  exact integral_compProd_mul_exp_sum_sub_mul_cgf_eq (fun ω => rfl) hG hK (fun w => rfl) hf hL he
    (g := fun _ σ => Φ fun p => K (σ p.val.1) (σ p.val.2))
    (hΦ.comp (measurable_pi_iff.2 fun p => hK.comp
      (show Measurable fun q : Ω × (Fin n → X) => (q.2 p.val.1, q.2 p.val.2) by fun_prop)))
    fun ω σ => hC _

end ProbabilityTheory

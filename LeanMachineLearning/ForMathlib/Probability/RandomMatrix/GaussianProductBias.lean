/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductRidge
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.OrthogonalInvariance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiMulVec

/-!
# The shrunk signal of a product of Gaussian matrices

Let `K = Yᵀ Y` for a normalised product `Y` of Gaussian layers and let `t` solve
`tr (K (K + t)⁻¹) = p`. The squared norm `|t (K + t)⁻¹ θ|²` of the part of a fixed vector `θ`
that ridge regression with penalty `t` misses concentrates: if `n_j / p → α_j > 1`, it is close to
`|θ|² (1 - (2 + D) / (α₀ (1 + D)))`, where `D = ∑ j ≤ L, (α j - 1)⁻¹`.

## Main results

* `ProbabilityTheory.map_conj_comp_gram_matrixProduct`: a function of the Gram matrix which
  commutes with an orthogonal conjugation has a conjugation invariant law.
* `ProbabilityTheory.exists_measurePreserving_matrixProduct_mul_orthogonal`: the law of the Gram
  matrix of a Gaussian product is invariant under orthogonal conjugation.
* `ProbabilityTheory.tendsto_measureReal_ridgeBias_gaussianProduct`: the limit of
  `|t (K + t)⁻¹ θ|²`.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, equation (12.25), derived there with replicas.
-/

public section

open Filter MeasureTheory Matrix
open scoped Topology

namespace ProbabilityTheory

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1

local notation "𝐊[" n ", " L ", " X "]" =>
  ((matrixProduct n L X)ᵀ * matrixProduct n L X)

local notation "𝐒[" n ", " L ", " lam ", " X "]" =>
  (((lam • (𝐊[n, L, X] + lam • 1)⁻¹) ^ 2 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ))

/-- The squared shrinkage matrix of a Gaussian product depends measurably on the layers. -/
private lemma measurable_shrink_sq (n : ℕ → ℕ) (L : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Measurable fun X : ∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ =>
      fun i j => 𝐒[n, L, lam, X] i j := by
  have hpsd (X : ∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) : (𝐊[n, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct n L X)
  have hK : Continuous fun X => 𝐊[n, L, X] :=
    (continuous_matrixProduct n L).matrix_transpose.matrix_mul (continuous_matrixProduct n L)
  have hc : Continuous fun X => 𝐒[n, L, lam, X] :=
    ((continuous_inv_add_smul_one hK hpsd hlam).const_smul lam).pow 2
  exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => (hc.matrix_elem i j).measurable

open scoped Matrix.Norms.L2Operator

/-- **Rotating the input of a Gaussian product.** For an orthogonal `Q` there is a
measure-preserving change of the layers that multiplies the product by `Q` on the right, when
there is at least one layer, and in all cases conjugates the Gram matrix by `Q`. -/
theorem exists_measurePreserving_matrixProduct_mul_orthogonal (n : ℕ → ℕ) (L : ℕ)
    (Q : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (hQ : Qᵀ * Q = 1) :
    ∃ g : (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) →
        (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ),
      MeasurePreserving g (Γ[n, L]) (Γ[n, L]) ∧ ∀ X, 𝐊[n, L, g X] = Qᵀ * 𝐊[n, L, X] * Q := by
  let f : ∀ ℓ : ℕ, (Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) → (Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) :=
    fun ℓ => match ℓ with
      | 0 => fun W i k => (Matrix.of W * Q) i k
      | _ + 1 => id
  have hf (ℓ : ℕ) : MeasurePreserving (f ℓ)
      (Measure.pi fun _ : Fin (n (ℓ + 1)) => Measure.pi fun _ : Fin (n ℓ) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin (n (ℓ + 1)) => Measure.pi fun _ : Fin (n ℓ) => gaussianReal 0 1) := by
    cases ℓ with
    | zero =>
      have hm : Measurable fun W : Fin (n 1) → Fin (n 0) → ℝ =>
          fun i k => (Matrix.of W * Q) i k := by
        refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
        simp only [Matrix.mul_apply, Matrix.of_apply]
        fun_prop
      exact ⟨hm, map_gaussianMatrix_mul_orthonormal Q hQ⟩
    | succ ℓ => exact .id _
  refine ⟨fun X ℓ => f ℓ (X ℓ), measurePreserving_pi _ _ fun ℓ => hf ℓ, fun X => ?_⟩
  have hprod (M : ℕ) (hM : 0 < M) (Y : ∀ ℓ : Fin M, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) :
      matrixProduct n M (fun ℓ => f ℓ (Y ℓ)) = matrixProduct n M Y * Q := by
    induction M with
    | zero => exact absurd hM (lt_irrefl 0)
    | succ M ih =>
      rcases M.eq_zero_or_pos with rfl | hM'
      · simp only [matrixProduct, Matrix.mul_one, Matrix.smul_mul]
        rfl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM'
        rw [matrixProduct, matrixProduct.eq_2 n (m + 1) Y]
        rw [Matrix.smul_mul, Matrix.mul_assoc]
        exact congrArg _ (congrArg _ (ih hM' fun ℓ => Y ℓ.castSucc))
  rcases L.eq_zero_or_pos with rfl | hL
  · simp only [matrixProduct, transpose_one, Matrix.mul_one]
    exact hQ.symm
  rw [hprod L hL, transpose_mul]
  simp only [Matrix.mul_assoc]

section Shrinkage

variable {d : Type*} [Fintype d] [DecidableEq d] {M : Matrix d d ℝ}

/-- The normalised trace of the squared shrinkage matrix. -/
private lemma abs_trace_shrink_sq_sub_le {K R : Matrix d d ℝ} {t p n α D δ : ℝ}
    (hR : R = 1 - K * (K + t • 1)⁻¹) (hn : Fintype.card d = n) (hp : 0 < p) (hpn : p ≤ n)
    (hα : 1 < α) (hD : 0 ≤ D) (htr : (K * (K + t • 1)⁻¹).trace = p)
    (hS : |((K * (K + t • 1)⁻¹) ^ 2).trace / p - D / (1 + D)| ≤ δ)
    (hr : |p / n - α⁻¹| ≤ δ / 4) :
    |(R ^ 2).trace / n - (1 - (2 + D) / (α * (1 + D)))| ≤ 7 * δ / 4 := by
  have hn0 : 0 < n := hp.trans_le hpn
  set T := K * (K + t • 1)⁻¹ with hT
  have htr2 : (R ^ 2).trace = n - 2 * p + (T ^ 2).trace := by
    rw [hR, sq, sq]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, trace_sub, trace_one, htr, hn]
    ring
  set r := p / n with hrdef
  set q := D / (1 + D) with hq
  set s := (T ^ 2).trace / p with hs
  have h1D : 0 < 1 + D := by linarith
  have e : (R ^ 2).trace / n - (1 - (2 + D) / (α * (1 + D))) =
      -2 * (r - α⁻¹) + (s - q) * r + q * (r - α⁻¹) := by
    have hα0 : α ≠ 0 := (one_pos.trans hα).ne'
    rw [htr2, hrdef, hq, hs]
    field_simp
    ring
  have hr0 : 0 ≤ r := div_nonneg hp.le hn0.le
  have hr1 : r ≤ 1 := (div_le_one hn0).2 hpn
  have hq0 : 0 ≤ q := div_nonneg hD h1D.le
  have hq1 : q ≤ 1 := (div_le_one h1D).2 (by linarith)
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have b1 : |-2 * (r - α⁻¹)| ≤ 2 * (δ / 4) := by
    rw [abs_mul, abs_neg, abs_two]
    exact mul_le_mul_of_nonneg_left hr zero_le_two
  have b2 : |(s - q) * r| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact (mul_le_of_le_one_right (abs_nonneg _) hr1).trans hS
  have b3 : |q * (r - α⁻¹)| ≤ δ / 4 := by
    rw [abs_mul, abs_of_nonneg hq0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq1).trans hr
  linarith

/-- The deterministic step for the shrunk signal. -/
private lemma abs_dotProduct_shrink_sub_lt {K : Matrix d d ℝ} (hK : K.PosSemidef)
    {t lam p n α D δ ε H : ℝ} (ht : 0 < t) (hlam : 0 < lam) (θ : d → ℝ) (hp : 0 < p)
    (hn : Fintype.card d = n) (hpn : p ≤ n) (hα : 1 < α) (hD : 0 ≤ D)
    (htr : (K * (K + t • 1)⁻¹).trace = p) (htl : |t - lam| < δ * lam / 8)
    (hS : |((K * (K + t • 1)⁻¹) ^ 2).trace / p - D / (1 + D)| < δ)
    (hr : |p / n - α⁻¹| < δ / 4)
    (hC : θ ≠ 0 → |θ ⬝ᵥ ((lam • (K + lam • 1)⁻¹) ^ 2 *ᵥ θ) / (θ ⬝ᵥ θ) -
      ((lam • (K + lam • 1)⁻¹) ^ 2).trace / n| < δ)
    (hθ : θ ⬝ᵥ θ ≤ H - 1) (hH : 0 < H) (hδ : δ = ε / (4 * H)) (hε : 0 < ε) :
    |((t • (K + t • 1)⁻¹) *ᵥ θ) ⬝ᵥ ((t • (K + t • 1)⁻¹) *ᵥ θ) -
      θ ⬝ᵥ θ * (1 - (2 + D) / (α * (1 + D)))| < ε := by
  have hδ0 : 0 < δ := hδ ▸ div_pos hε (mul_pos (by norm_num) hH)
  have hn0 : 0 < n := hp.trans_le hpn
  obtain ⟨et, st, -⟩ := hK.smul_inv_add_smul_one_facts ht
  set R := t • (K + t • 1)⁻¹ with hR
  set A := (lam • (K + lam • 1)⁻¹) ^ 2 with hA
  have hQ : (R *ᵥ θ) ⬝ᵥ (R *ᵥ θ) = θ ⬝ᵥ (R ^ 2 *ᵥ θ) := by
    rw [sq, ← mulVec_mulVec, dotProduct_mulVec θ R]
    rw [← mulVec_transpose, st]
  have hθ0 : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun i _ => mul_self_nonneg (θ i)
  have hBA : ‖R ^ 2 - A‖ ≤ δ / 2 := by
    refine (hK.norm_smul_inv_add_smul_one_sq_sub_le ht hlam).trans ?_
    rw [div_le_iff₀ hlam]
    linarith
  have h1 : |θ ⬝ᵥ (R ^ 2 *ᵥ θ) - θ ⬝ᵥ (A *ᵥ θ)| ≤ δ / 2 * (θ ⬝ᵥ θ) := by
    rw [← dotProduct_sub, ← sub_mulVec]
    refine (abs_dotProduct_mulVec_le _ _ _).trans ?_
    rw [Real.mul_self_sqrt hθ0]
    exact mul_le_mul_of_nonneg_right hBA hθ0
  have h2 : |θ ⬝ᵥ (A *ᵥ θ) - θ ⬝ᵥ θ * (A.trace / n)| ≤ δ * (θ ⬝ᵥ θ) := by
    rcases eq_or_ne θ 0 with h0 | h0
    · simp [h0]
    have hpos : 0 < θ ⬝ᵥ θ := hθ0.lt_of_ne' fun h => h0 (dotProduct_self_eq_zero.1 h)
    have e : θ ⬝ᵥ (A *ᵥ θ) - θ ⬝ᵥ θ * (A.trace / n) =
        θ ⬝ᵥ θ * (θ ⬝ᵥ (A *ᵥ θ) / (θ ⬝ᵥ θ) - A.trace / n) := by
      rw [mul_sub, mul_div_cancel₀ _ hpos.ne']
    rw [e, abs_mul, abs_of_pos hpos, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hC h0).le hpos.le
  have h3 : |A.trace / n - (R ^ 2).trace / n| ≤ δ / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    rw [← trace_sub, ← hn, mul_comm]
    refine (abs_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [norm_sub_rev]
    exact hBA
  have h4 : |(R ^ 2).trace / n - (1 - (2 + D) / (α * (1 + D)))| ≤ 7 * δ / 4 :=
    abs_trace_shrink_sq_sub_le et hn hp hpn hα hD htr hS.le hr.le
  have hfin : |θ ⬝ᵥ (R ^ 2 *ᵥ θ) - θ ⬝ᵥ θ * (1 - (2 + D) / (α * (1 + D)))| ≤
      (θ ⬝ᵥ θ) * (15 * δ / 4) := by
    set b := 1 - (2 + D) / (α * (1 + D))
    have m (x y c : ℝ) (h : |x - y| ≤ c) : |θ ⬝ᵥ θ * x - θ ⬝ᵥ θ * y| ≤ θ ⬝ᵥ θ * c := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hθ0]
      exact mul_le_mul_of_nonneg_left h hθ0
    have m3 := m _ _ _ h3
    have m4 := m _ _ _ h4
    rw [abs_le] at h1 h2 m3 m4 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, m3.1, m3.2, m4.1, m4.2]
  rw [hQ]
  refine hfin.trans_lt ?_
  rw [show ε = 4 * δ * H by rw [hδ]; field_simp]
  nlinarith [mul_le_mul_of_nonneg_left hθ hδ0.le, mul_pos hδ0 hH]

end Shrinkage

/-- **Invariance of a function of the Gram matrix of a Gaussian product.** Let `f` commute with
conjugation by the orthogonal matrix `Q` on positive semidefinite matrices. Then `f (XᵀX)` and
`Q f (XᵀX) Qᵀ` have the same law. -/
theorem map_conj_comp_gram_matrixProduct (n : ℕ → ℕ) (L : ℕ)
    {f : Matrix (Fin (n 0)) (Fin (n 0)) ℝ → Matrix (Fin (n 0)) (Fin (n 0)) ℝ}
    (hfm : Measurable fun X : ∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ =>
      fun i j => f (𝐊[n, L, X]) i j)
    (Q : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (hQ : Qᵀ * Q = 1)
    (hf : ∀ K : Matrix (Fin (n 0)) (Fin (n 0)) ℝ, K.PosSemidef →
      f (Q * K * Qᵀ) = Q * f K * Qᵀ) :
    (Γ[n, L]).map (fun X i j => (Q * f (𝐊[n, L, X]) * Qᵀ) i j) =
      (Γ[n, L]).map (fun X i j => f (𝐊[n, L, X]) i j) := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  obtain ⟨g, hg, hK⟩ := exists_measurePreserving_matrixProduct_mul_orthogonal n L Qᵀ
    (by rwa [transpose_transpose])
  have e : (fun X i j => (Q * f (𝐊[n, L, X]) * Qᵀ) i j) =
      (fun X i j => f (𝐊[n, L, X]) i j) ∘ g := by
    funext X i j
    have hpsd : (𝐊[n, L, X]).PosSemidef := by
      simpa using posSemidef_conjTranspose_mul_self (matrixProduct n L X)
    rw [Function.comp_apply, hK X, transpose_transpose, hf _ hpsd]
  rw [e, ← Measure.map_map hfm hg.measurable, hg.map_eq]

/-- The law of the squared shrinkage matrix of a Gaussian product is invariant under orthogonal
conjugation. -/
private lemma map_conj_shrink_sq (n : ℕ → ℕ) (L : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (Q : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (hQ : Qᵀ * Q = 1)
    (hAm : Measurable fun X : ∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ =>
      fun i j => 𝐒[n, L, lam, X] i j) :
    (Γ[n, L]).map (fun X i j => (Q * Matrix.of (fun i j =>
        𝐒[n, L, lam, X] i j) * Qᵀ) i j) =
      (Γ[n, L]).map (fun X i j => 𝐒[n, L, lam, X] i j) := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  refine map_conj_comp_gram_matrixProduct n L
    (f := fun K => (lam • (K + lam • 1)⁻¹) ^ 2) hAm Q hQ fun K hpsd => ?_
  have hinv : (Q * K * Qᵀ + lam • 1)⁻¹ = Q * (K + lam • 1)⁻¹ * Qᵀ := by
    refine inv_eq_right_inv ?_
    have h : (K + lam • 1) * (K + lam • 1)⁻¹ = 1 := mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).1 (hpsd.isUnit_add_smul_one hlam))
    have e : Q * K * Qᵀ + lam • 1 = Q * (K + lam • 1) * Qᵀ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul]
      rw [Matrix.smul_mul, Matrix.mul_one, hQ']
    rw [e]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, ← Matrix.mul_assoc (K + lam • 1)]
    rw [h, Matrix.one_mul, hQ']
  have hR : lam • (Q * K * Qᵀ + lam • 1)⁻¹ = Q * (lam • (K + lam • 1)⁻¹) * Qᵀ := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
  rw [hR, sq, sq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]

/-- The quadratic form of the squared shrinkage matrix at a fixed vector concentrates, by the
orthogonal invariance of the law of the Gram matrix. -/
private lemma tendsto_measureReal_quadForm_resolvent_gaussianProduct {n : ℕ → ℕ → ℕ} {L : ℕ}
    (hn0 : Tendsto (fun k => n k 0) atTop atTop) (θ : ∀ k, Fin (n k 0) → ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) :
    Tendsto (fun k => (Γ[n k, L]).real {X | θ k ≠ 0 ∧
      δ ≤ |θ k ⬝ᵥ (𝐒[n k, L, lam, X] *ᵥ θ k) / (θ k ⬝ᵥ θ k) -
        𝐒[n k, L, lam, X].trace / n k 0|}) atTop (𝓝 0) := by
  have hb : Tendsto (fun k => (8 / δ ^ 2 + 8) / (n k 0 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn0)
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hb
  filter_upwards [hn0.eventually_gt_atTop 0] with k hk
  have : Nonempty (Fin (n k 0)) := Fin.pos_iff_nonempty.1 hk
  by_cases hθ : θ k = 0
  · simp only [hθ, ne_eq, not_true_eq_false, false_and, Set.ofPred_false, measureReal_empty]
    positivity
  let A : (∀ ℓ : Fin L, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) → Fin (n k 0) → Fin (n k 0) → ℝ :=
    fun X i j => 𝐒[n k, L, lam, X] i j
  have hpsd (X) : (𝐊[n k, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  have hAm : Measurable A := measurable_shrink_sq (n k) L hlam
  have e (M : Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ) : Matrix.of (fun i j => M i j) = M := rfl
  have hA (X) : ‖Matrix.of (A X)‖ ≤ 1 := by
    refine (congrArg norm (e 𝐒[n k, L, lam, X])).trans_le ?_
    have h := ((hpsd X).smul_inv_add_smul_one_facts hlam).2.2
    rw [sq]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans h)
  refine (measureReal_mono fun X hX => ?_).trans
    (measure_le_abs_quadForm_div_sub_trace_of_orthogonalInvariant hAm hA
      (fun Q hQ => map_conj_shrink_sq (n k) L hlam Q hQ hAm) hθ hδ |>.trans_eq
        (by simp only [Fintype.card_fin]))
  have eA : Matrix.of (A X) = 𝐒[n k, L, lam, X] := e 𝐒[n k, L, lam, X]
  rw [Set.mem_ofPred_eq, eA, Fintype.card_fin]
  exact hX.2

/-- **The shrunk signal at the ridge parameter** of a Gaussian product: if `t` solves
`tr (K (K + t)⁻¹) = p` and `n_j / p → α_j > 1`, then for bounded vectors `θ` the squared norm
`|t (K + t)⁻¹ θ|²` is close to `|θ|² (1 - (2 + D) / (α₀ (1 + D)))`, `D = ∑ j ≤ L, (α j - 1)⁻¹`. -/
theorem tendsto_measureReal_ridgeBias_gaussianProduct {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ → ℕ}
    {α : ℕ → ℝ} (hp : Tendsto p atTop atTop) (hα : ∀ j ≤ L, 1 < α j)
    (hratio : ∀ j ≤ L, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j)))
    {h : ℝ} (θ : ∀ k, Fin (n k 0) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (Γ[n k, L]).real {X | ∃ t : ℝ, 0 < t ∧
      (𝐊[n k, L, X] * (𝐊[n k, L, X] + t • 1)⁻¹).trace = (p k : ℝ) ∧
      ε ≤ |((t • (𝐊[n k, L, X] + t • 1)⁻¹) *ᵥ θ k) ⬝ᵥ ((t • (𝐊[n k, L, X] + t • 1)⁻¹) *ᵥ θ k) -
        θ k ⬝ᵥ θ k * (1 - (2 + ∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹) /
          (α 0 * (1 + ∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹)))|}) atTop (𝓝 0) := by
  classical
  set D := ∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹ with hD
  have hα0 : 1 < α 0 := hα 0 L.zero_le
  have hα0' : 0 < α 0 := one_pos.trans hα0
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j hj =>
    inv_nonneg.2 (sub_pos.2 (hα j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))).le
  set lam := α 0 * ∏ j ∈ Finset.range (L + 1), (1 - (α j)⁻¹) with hlamdef
  have hlam : 0 < lam := mul_pos hα0' (Finset.prod_pos fun j hj => sub_pos.2
    (inv_lt_one_of_one_lt₀ (hα j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))))
  set H := max h 0 + 1 with hH
  have hH0 : 0 < H := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  set δ := ε / (4 * H) with hδdef
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hH0)
  set η := min δ (δ * lam / 8) with hη
  have hη0 : 0 < η := lt_min hδ (by positivity)
  obtain ⟨hn0, -, -⟩ := tendsto_width_ratios hp hα hratio
  have hK := tendsto_measureReal_ridgeParameter_gaussianProduct hp hα hratio hη0
  have hS := tendsto_measureReal_secondTrace_gaussianProduct hp hα hratio hη0
  have hC := tendsto_measureReal_quadForm_resolvent_gaussianProduct (L := L) hn0 θ hlam hδ
  have hsum := (hK.add hS).add hC
  simp only [add_zero] at hsum
  have hr : Tendsto (fun k => (p k : ℝ) / n k 0) atTop (𝓝 (α 0)⁻¹) := by
    simpa only [inv_div] using (hratio 0 L.zero_le).inv₀ hα0'.ne'
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [Metric.tendsto_nhds.1 hr (δ / 4) (by positivity), hp.eventually_gt_atTop 0,
    hn0.eventually_gt_atTop 0, (hratio 0 L.zero_le).eventually_const_lt hα0]
    with k hkr hkp hkn hlt
  rw [Real.dist_eq] at hkr
  refine (measureReal_mono ?_).trans <| (measureReal_union_le _ _).trans <|
    add_le_add_left (measureReal_union_le _ _) _
  rintro X ⟨t, ht, htr, hfar⟩
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_and, not_exists, not_le] at hcon
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
  have hpsd : (𝐊[n k, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  have : Nonempty (Fin (n k 0)) := Fin.pos_iff_nonempty.1 hkn
  refine hfar.not_gt (abs_dotProduct_shrink_sub_lt hpsd ht hlam (θ k) (Nat.cast_pos.2 hkp)
    (by rw [Fintype.card_fin]) ((one_lt_div (Nat.cast_pos.2 hkp)).1 hlt).le hα0 hD0 htr
    ((h1 t ht htr).trans_le (min_le_right _ _))
    ((h2 t ht htr).trans_le (min_le_left _ _)) hkr (fun hθ0 => h3 hθ0)
    (by simpa [hH] using (hθ k).trans (le_max_left h 0)) hH0 hδdef hε)

end ProbabilityTheory

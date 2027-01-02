/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OrthogonalProjection
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import TauCeti.Analysis.Matrix.RowMajor.MinimalStretch
import TauCeti.Analysis.Matrix.MeasurableSpace
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.GramProjectorRow
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ProdSection
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.QuadraticFormVariance
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianMinimalStretch
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomMatrixFoundations

/-!
# The projector off anisotropic Gaussian features, in any direction

Features `F = diag(√s) G` in dimension `d`, with `G` a `d × r` standard Gaussian matrix, `r < d`
and `0 < s₀ ≤ sᵢ ≤ s₁`. Let `κ > 0` solve `∑ᵢ sᵢ / (sᵢ + κ) = r` and `Q = 1 - F (Fᵀ F)⁻¹ Fᵀ`.
Then for **every** vector `u`, `uᵀ Q u` is close to `∑ᵢ uᵢ² κ / (sᵢ + κ)`, with a bound on the
mean square error that depends only on `‖u‖`, `d`, `r`, `s₀` and `s₁`.

The argument is elementary. Each diagonal entry is `Qᵢᵢ = 1 / (1 + fᵢᵀ Nᵢ⁻¹ fᵢ)`, where `fᵢ` is
row `i` of `F` and `Nᵢ` is the Gram matrix of the other rows. The quadratic form concentrates
around `sᵢ tr Nᵢ⁻¹`, which is close to `sᵢ tr (Fᵀ F)⁻¹`; the identity `tr Q = d - r` then fixes
the common value. The off-diagonal part is small because changing the sign of one row of `G` does
not change its law.

## Main results

* `LinearRegression.DoubleDescent.integral_sq_projector_quadForm_sub_le`: the mean square error.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  equations (12.22) and (12.23): the limit of the ridgeless risk with structured feature
  covariances and a fixed target, derived there by the replica method. The proof here is not in
  the thesis.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology

namespace LinearRegression.DoubleDescent

local notation "μ[" r "]" => Measure.pi fun _ : Fin r => gaussianReal 0 1

local notation "γ[" d ", " r "]" => Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin r =>
  gaussianReal 0 1

/-- The features `diag(√s) G`. -/
local notation "𝐅[" s ", " G "]" => (diagonal (fun i => √(s i)) * Matrix.of G)

/-- The projector off the span of the features. -/
local notation "𝐐[" s ", " G "]" => (1 - gramProjector 𝐅[s, G])

/-- The rows of `G` other than `i`. -/
local notation "𝐆[" G ", " i "]" => fun k => G (Fin.succAbove i k)

/-- The Gram matrix of the features without row `i`. -/
local notation "𝐍[" s ", " W ", " i "]" =>
  ((𝐅[fun k => s (Fin.succAbove i k), W])ᵀ * 𝐅[fun k => s (Fin.succAbove i k), W])

section Deterministic

variable {d r : ℕ} {s : Fin (d + 1) → ℝ} {s0 s1 c : ℝ} {G : Fin (d + 1) → Fin r → ℝ}

private lemma isStarProjection_one_sub {m : Type*} [Fintype m] [DecidableEq m]
    (F : Matrix m (Fin r) ℝ) : IsStarProjection (1 - gramProjector F) :=
  (isOrthogonalProjection_gramProjector F).one_sub

private lemma features_row {m : Type*} [Fintype m] [DecidableEq m] (s : m → ℝ)
    (G : m → Fin r → ℝ) (i : m) : 𝐅[s, G] i = √(s i) • G i := by
  ext j; simp [diagonal_mul]

private lemma gram_eq_add_row (i : Fin (d + 1)) :
    (𝐅[s, G])ᵀ * 𝐅[s, G] = 𝐍[s, 𝐆[G, i], i] + vecMulVec (𝐅[s, G] i) (𝐅[s, G] i) := by
  ext a b
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, vecMulVec_apply]
  rw [Fin.sum_univ_succAbove _ i, add_comm]
  simp only [transpose_apply, diagonal_mul, of_apply]

private lemma isHermitian_gram {m : Type*} [Fintype m] (F : Matrix m (Fin r) ℝ) :
    (Fᵀ * F).IsHermitian := by
  have h := isHermitian_conjTranspose_mul_self F
  rwa [conjTranspose_eq_transpose_of_trivial] at h

private lemma gramProjector_apply_eq (i j : Fin (d + 1)) :
    gramProjector 𝐅[s, G] i j =
      𝐅[s, G] i ⬝ᵥ (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹ *ᵥ 𝐅[s, G] j) := by
  rw [gramProjector_def, Matrix.mul_assoc]
  rfl

/-- The entries of the projector in the row `i`, through the leave-one-out Gram matrix. -/
private lemma projector_row (i : Fin (d + 1)) (hN : (𝐍[s, 𝐆[G, i], i]).PosDef) :
    𝐐[s, G] i i = (1 + 𝐅[s, G] i ⬝ᵥ ((𝐍[s, 𝐆[G, i], i])⁻¹ *ᵥ 𝐅[s, G] i))⁻¹ ∧
      ∀ k : Fin d, 𝐐[s, G] i (i.succAbove k) = -(𝐐[s, G] i i *
        (𝐅[s, G] (i.succAbove k) ⬝ᵥ ((𝐍[s, 𝐆[G, i], i])⁻¹ *ᵥ 𝐅[s, G] i))) := by
  set τ := 𝐅[s, G] i ⬝ᵥ ((𝐍[s, 𝐆[G, i], i])⁻¹ *ᵥ 𝐅[s, G] i) with hτ
  have hτ0 : 0 ≤ τ := by
    have h := hN.inv.posSemidef.dotProduct_mulVec_nonneg (𝐅[s, G] i)
    rwa [star_trivial] at h
  have h1 : 1 + τ ≠ 0 := (add_pos_of_pos_of_nonneg one_pos hτ0).ne'
  have hsm := inv_add_vecMulVec_mulVec hN.isUnit (𝐅[s, G] i) (𝐅[s, G] i)
  rw [← gram_eq_add_row, Ring.inverse_eq_inv', ← hτ] at hsm
  have hii : 𝐐[s, G] i i = (1 + τ)⁻¹ := by
    rw [Matrix.sub_apply, one_apply_eq, gramProjector_apply_eq, hsm]
    rw [dotProduct_smul, ← hτ, smul_eq_mul]
    field_simp
    ring
  refine ⟨hii, fun k => ?_⟩
  have hsymm : (gramProjector 𝐅[s, G]) i (i.succAbove k) =
      (gramProjector 𝐅[s, G]) (i.succAbove k) i := by
    conv_lhs => rw [← gramProjector_transpose 𝐅[s, G]]
    rfl
  rw [Matrix.sub_apply, one_apply_ne (Fin.succAbove_ne i k).symm, zero_sub, hsymm]
  rw [gramProjector_apply_eq, hsm, dotProduct_smul, hii]
  rw [smul_eq_mul]

/-- The leave-one-out Gram matrix is coercive when the other rows of `G` stretch every vector. -/
private lemma le_dotProduct_gram {i : Fin (d + 1)} {l : ℝ} (hs0 : 0 ≤ s0) (hs : ∀ k, s0 ≤ s k)
    (hW : ∀ v, l * (v ⬝ᵥ v) ≤ (Matrix.of 𝐆[G, i] *ᵥ v) ⬝ᵥ (Matrix.of 𝐆[G, i] *ᵥ v))
    (v : Fin r → ℝ) : s0 * l * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((𝐍[s, 𝐆[G, i], i]) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hW v) hs0).trans ?_
  simp only [dotProduct, Finset.mul_sum, ← mulVec_mulVec, mulVec_diagonal]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := hs (i.succAbove k)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hs0.trans hk)]
  exact mul_le_mul_of_nonneg_right hk (mul_self_nonneg _)

/-- On the good event, the diagonal entry is close to a function of the full Gram matrix. -/
private lemma abs_projector_diag_sub_le {i : Fin (d + 1)} {η : ℝ} (hc : 0 < c)
    (hs : ∀ k, s k ∈ Set.Icc 0 s1) (hN : (𝐍[s, 𝐆[G, i], i]).PosDef)
    (hNc : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((𝐍[s, 𝐆[G, i], i]) *ᵥ v))
    (hdev : |G i ⬝ᵥ ((s i • (𝐍[s, 𝐆[G, i], i])⁻¹) *ᵥ G i) -
      (s i • (𝐍[s, 𝐆[G, i], i])⁻¹).trace| ≤ η) :
    |𝐐[s, G] i i - (1 + s i * (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹).trace)⁻¹| ≤ η + s1 / c := by
  have htr := trace_inv_sub_trace_inv_add_vecMulVec_mem_Icc hN hc hNc (𝐅[s, G] i)
  rw [← gram_eq_add_row] at htr
  set T := (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹).trace with hT
  set τ := 𝐅[s, G] i ⬝ᵥ ((𝐍[s, 𝐆[G, i], i])⁻¹ *ᵥ 𝐅[s, G] i) with hτ
  have hτ0 : 0 ≤ τ := by
    have h := hN.inv.posSemidef.dotProduct_mulVec_nonneg (𝐅[s, G] i)
    rwa [star_trivial] at h
  have hT0 : 0 ≤ T := by
    have h := posSemidef_conjTranspose_mul_self 𝐅[s, G]
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.inv.trace_nonneg
  have hsT : 0 ≤ s i * T := mul_nonneg (hs i).1 hT0
  have eτ : τ = G i ⬝ᵥ ((s i • (𝐍[s, 𝐆[G, i], i])⁻¹) *ᵥ G i) := by
    rw [hτ, features_row s G, mulVec_smul, dotProduct_smul]
    rw [smul_dotProduct, smul_smul, Real.mul_self_sqrt (hs i).1, smul_mulVec]
    rw [dotProduct_smul]
  rw [← eτ, trace_smul, smul_eq_mul] at hdev
  have h2 : |τ - s i * T| ≤ η + s1 / c := by
    refine (abs_sub_le τ (s i * (𝐍[s, 𝐆[G, i], i])⁻¹.trace) _).trans (add_le_add hdev ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hs i).1, abs_of_nonneg htr.1]
    rw [div_eq_mul_inv]
    exact mul_le_mul (hs i).2 htr.2 htr.1 ((hs i).1.trans (hs i).2)
  rw [(projector_row i hN).1, ← hτ]
  have h1 : (0 : ℝ) < 1 + τ := add_pos_of_pos_of_nonneg one_pos hτ0
  have h3 : (0 : ℝ) < 1 + s i * T := add_pos_of_pos_of_nonneg one_pos hsT
  rw [inv_sub_inv h1.ne' h3.ne', add_sub_add_left_eq_sub, abs_div, abs_of_pos (mul_pos h1 h3)]
  rw [abs_sub_comm]
  exact (div_le_self (abs_nonneg _) (by nlinarith [mul_nonneg hτ0 hsT])).trans h2

end Deterministic

section Scalar

/-- The errors `|1 / (1 + s T) - 1 / (1 + s / κ)|` at two levels of a spectrum in `[s₀, s₁]` are
within the factor `(s₁ / s₀)³`. -/
private lemma abs_level_le {a b T κ s0 s1 : ℝ} (hs0 : 0 < s0) (ha : a ∈ Set.Icc s0 s1)
    (hb : b ∈ Set.Icc s0 s1) (hT : 0 ≤ T) (hκ : 0 < κ) :
    |(1 + a * T)⁻¹ - (1 + a / κ)⁻¹| ≤
      (s1 / s0) ^ 3 * |(1 + b * T)⁻¹ - (1 + b / κ)⁻¹| := by
  have ha0 := hs0.trans_le ha.1
  have hb0 := hs0.trans_le hb.1
  have hs1 := ha0.trans_le ha.2
  have hq : 1 ≤ s1 / s0 := (one_le_div hs0).2 (ha.1.trans ha.2)
  have hab : a ≤ s1 / s0 * b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
    exact mul_le_mul ha.2 hb.1 hs0.le hs1.le
  have key (x : ℝ) (hx : 0 < x) : ∀ t, 0 ≤ t → 0 < 1 + x * t := fun t ht =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hx.le ht)
  have hk : 0 ≤ κ⁻¹ := (inv_pos.2 hκ).le
  have e (x : ℝ) (hx : 0 < x) : |(1 + x * T)⁻¹ - (1 + x / κ)⁻¹| =
      x * |κ⁻¹ - T| / ((1 + x * T) * (1 + x * κ⁻¹)) := by
    rw [div_eq_mul_inv x κ, inv_sub_inv (key x hx T hT).ne' (key x hx _ hk).ne', abs_div, abs_of_pos
      (mul_pos (key x hx T hT) (key x hx _ hk))]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hx]
  have hmono (t : ℝ) (ht : 0 ≤ t) : 1 + b * t ≤ s1 / s0 * (1 + a * t) := by
    have h1 : b ≤ s1 / s0 * a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
      exact mul_le_mul hb.2 ha.1 hs0.le hs1.le
    calc 1 + b * t ≤ s1 / s0 * 1 + s1 / s0 * a * t :=
          add_le_add (by rwa [mul_one]) (mul_le_mul_of_nonneg_right h1 ht)
      _ = s1 / s0 * (1 + a * t) := by ring
  rw [e a ha0, e b hb0, mul_div_assoc', div_le_div_iff₀
    (mul_pos (key a ha0 T hT) (key a ha0 _ hk)) (mul_pos (key b hb0 T hT) (key b hb0 _ hk))]
  have hprod := mul_le_mul (hmono T hT) (hmono _ hk) (key b hb0 _ hk).le
    (mul_nonneg (zero_le_one.trans hq) (key a ha0 T hT).le)
  have := mul_le_mul hab hprod (mul_pos (key b hb0 T hT) (key b hb0 _ hk)).le
    (mul_nonneg (zero_le_one.trans hq) hb0.le)
  refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right this
    (abs_nonneg (κ⁻¹ - T))).trans_eq (by ring))

/-- If `∑ᵢ qᵢ = ∑ᵢ 1 / (1 + sᵢ / κ)` and each `qᵢ` is within `δᵢ` of `1 / (1 + sᵢ T)`, then each
`qᵢ` is close to `1 / (1 + sᵢ / κ)`. -/
private lemma abs_sub_level_le {n : ℕ} {s q δ : Fin n → ℝ} {T κ s0 s1 : ℝ} (hs0 : 0 < s0)
    (hs : ∀ i, s i ∈ Set.Icc s0 s1) (hT : 0 ≤ T) (hκ : 0 < κ)
    (hsum : ∑ i, q i = ∑ i, (1 + s i / κ)⁻¹) (hq : ∀ i, |q i - (1 + s i * T)⁻¹| ≤ δ i)
    (i : Fin n) :
    |q i - (1 + s i / κ)⁻¹| ≤ δ i + (s1 / s0) ^ 3 * ((∑ j, δ j) / n) := by
  set e : Fin n → ℝ := fun j => (1 + s j * T)⁻¹ - (1 + s j / κ)⁻¹ with he
  have hsign : (∀ j, 0 ≤ e j) ∨ ∀ j, e j ≤ 0 := by
    have key (j : Fin n) : (1 + s j * T)⁻¹ - (1 + s j / κ)⁻¹ =
        s j * (κ⁻¹ - T) / ((1 + s j * T) * (1 + s j / κ)) := by
      have hj := hs0.trans_le (hs j).1
      have h1 : (0 : ℝ) < 1 + s j * T := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hj.le hT)
      have h2 : (0 : ℝ) < 1 + s j / κ := add_pos_of_pos_of_nonneg one_pos (div_pos hj hκ).le
      rw [inv_sub_inv h1.ne' h2.ne', add_sub_add_left_eq_sub]
      congr 1
      ring
    have hden (j : Fin n) : 0 ≤ (1 + s j * T) * (1 + s j / κ) := by
      have hj := hs0.trans_le (hs j).1
      exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg hj.le hT))
        (add_nonneg zero_le_one (div_pos hj hκ).le)
    rcases le_total T κ⁻¹ with h | h
    · refine Or.inl fun j => le_of_le_of_eq (div_nonneg
        (mul_nonneg (hs0.le.trans (hs j).1) (sub_nonneg.2 h)) (hden j)) (key j).symm
    · refine Or.inr fun j => le_of_eq_of_le (key j) (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hs0.le.trans (hs j).1) (sub_nonpos.2 h)) (hden j))
  have habs : ∑ j, |e j| = |∑ j, e j| := by
    rcases hsign with h | h
    · rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h j)]
      exact Finset.sum_congr rfl fun j _ => abs_of_nonneg (h j)
    · rw [abs_of_nonpos (Finset.sum_nonpos fun j _ => h j), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => abs_of_nonpos (h j)
  have htot : ∑ j, |e j| ≤ ∑ j, δ j := by
    rw [habs, he]
    dsimp only
    rw [Finset.sum_sub_distrib, ← hsum, ← Finset.sum_sub_distrib, ← abs_neg]
    rw [← Finset.sum_neg_distrib]
    simp only [neg_sub]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hq j)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hK : 0 ≤ (s1 / s0) ^ 3 :=
    pow_nonneg (div_nonneg (hs0.le.trans ((hs i).1.trans (hs i).2)) hs0.le) 3
  have hone : |e i| ≤ (s1 / s0) ^ 3 * ((∑ j, δ j) / n) := by
    have h : ∑ _j : Fin n, |e i| ≤ ∑ j, (s1 / s0) ^ 3 * |e j| :=
      Finset.sum_le_sum fun j _ => abs_level_le hs0 (hs i) (hs j) hT hκ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [← Finset.mul_sum] at h
    rw [mul_div_assoc', le_div_iff₀' hn]
    exact h.trans (mul_le_mul_of_nonneg_left htot hK)
  exact (abs_sub_le _ (1 + s i * T)⁻¹ _).trans (add_le_add (hq i) hone)

end Scalar

section Probability

variable {d r : ℕ} {s : Fin (d + 1) → ℝ} {s0 s1 c p κ : ℝ}

/-- The integral over `G` as an integral over row `i` and the other rows. -/
private lemma integral_row_split (i : Fin (d + 1)) {f : (Fin (d + 1) → Fin r → ℝ) → ℝ}
    (hf : Integrable f γ[d + 1, r]) :
    Integrable (fun z => f (i.insertNth z.1 z.2)) (μ[r].prod γ[d, r]) ∧
      ∫ G, f G ∂γ[d + 1, r] = ∫ z, f (i.insertNth z.1 z.2) ∂(μ[r].prod γ[d, r]) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => μ[r]) i).symm _
  exact ⟨(h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf,
    (h.integral_comp' f).symm⟩

private lemma insertNth_rows (i : Fin (d + 1)) (g : Fin r → ℝ) (W : Fin d → Fin r → ℝ) :
    (fun k => (i.insertNth g W : Fin (d + 1) → Fin r → ℝ) (i.succAbove k)) = W := by
  ext k; simp

/-- A tall Gaussian matrix stretches every vector by at least `(√d - √r) / 2`, outside an event of
probability `exp (-(√d - √r)² / 8)`. -/
private lemma exists_bad_set (hr : 0 < r) (hrd : r ≤ d) :
    ∃ B : Set (Fin d → Fin r → ℝ), MeasurableSet B ∧
      γ[d, r].real B ≤ Real.exp (-(√(d : ℝ) - √(r : ℝ)) ^ 2 / 8) ∧
      ∀ W ∉ B, ∀ v : Fin r → ℝ, ((√(d : ℝ) - √(r : ℝ)) / 2) ^ 2 * (v ⬝ᵥ v) ≤
        (Matrix.of W *ᵥ v) ⬝ᵥ (Matrix.of W *ᵥ v) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  set l := (√(d : ℝ) - √(r : ℝ)) / 2 with hl
  have hl0 : 0 ≤ l := by
    have := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ).2 hrd)
    rw [hl]; linarith
  set T : (Fin d → Fin r → ℝ) → EuclideanSpace ℝ (Fin d × Fin r) :=
    fun W => WithLp.toLp 2 (Function.uncurry W) with hT
  have hTm : Measurable T :=
    (PiLp.continuous_toLp 2 _).measurable.comp measurable_uncurry
  have hmap : γ[d, r].map T = stdGaussian (EuclideanSpace ℝ (Fin d × Fin r)) := by
    rw [← map_pi_eq_stdGaussian, ← (measurePreserving_curry_symm (ι := Fin d) (κ := Fin r)
      (fun _ _ => gaussianReal 0 1)).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  set A : Set (EuclideanSpace ℝ (Fin d × Fin r)) :=
    {x | (Matrix.toEuclideanLin (EuclideanSpace.toMatrix x)).minimalStretch ≤ l} with hA
  have hAm : MeasurableSet A :=
    (EuclideanSpace.lipschitzWith_minimalStretch_toMatrix
      (m := Fin d) (n := Fin r)).continuous.measurable measurableSet_Iic
  refine ⟨T ⁻¹' A, hTm hAm, ?_, fun W hW v => ?_⟩
  · rw [← map_measureReal_apply hTm hAm, hmap]
    have h := TauCeti.Probability.measureReal_minimalStretch_le_sqrt_sub_sqrt_sub_le
      (m := Fin d) (n := Fin r) hl0
    have e : √(d : ℝ) - √(r : ℝ) - l = l := by rw [hl]; ring
    have e2 : -(√(d : ℝ) - √(r : ℝ)) ^ 2 / 8 = -l ^ 2 / 2 := by rw [hl]; ring
    rw [Fintype.card_fin, Fintype.card_fin, e] at h
    rwa [e2]
  · have hW' : l < (Matrix.toEuclideanLin (Matrix.of W)).minimalStretch := by
      have e : EuclideanSpace.toMatrix (T W) = Matrix.of W := by ext; simp [hT]
      simpa only [Set.mem_preimage, hA, Set.mem_ofPred_eq, e, not_le] using hW
    have h := (mul_le_mul_of_nonneg_right hW'.le (norm_nonneg (WithLp.toLp 2 v))).trans
      ((Matrix.toEuclideanLin (Matrix.of W)).minimalStretch_mul_norm_le_norm_apply
        (WithLp.toLp 2 v))
    have h2 := pow_le_pow_left₀ (mul_nonneg hl0 (norm_nonneg _)) h 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
    simpa [dotProduct, sq] using h2

/-- An entry of the projector off the features is measurable. -/
theorem measurable_projector {m : Type*} [Fintype m] [DecidableEq m] (s : m → ℝ) (i j : m) :
    Measurable fun G : m → Fin r → ℝ => 𝐐[s, G] i j := by
  have hF : Measurable fun G : m → Fin r → ℝ => 𝐅[s, G] :=
    Measurable.matrix_mul measurable_const (Measurable.of_eval fun a =>
      Measurable.of_eval fun b => (measurable_pi_apply b).comp (measurable_pi_apply a))
  have hinv := TauCeti.measurable_matrix_inv.comp (hF.matrix_transpose.matrix_mul hF)
  have hP := (hF.matrix_mul hinv).matrix_mul hF.matrix_transpose
  simp only [gramProjector_def, Matrix.sub_apply]
  exact measurable_const.sub ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hP))

/-- An entry of the projector off the features is at most one in absolute value. -/
theorem abs_projector_le_one {m : Type*} [Fintype m] [DecidableEq m] {s : m → ℝ}
    (G : m → Fin r → ℝ) (i j : m) :
    |𝐐[s, G] i j| ≤ 1 := by
  obtain ⟨h, hsq⟩ := IsStarProjection.apply_self_mem_and_sum_sq (isStarProjection_one_sub 𝐅[s, G]) i
  refine (sq_le_one_iff_abs_le_one _).1 ?_
  exact (Finset.single_le_sum (f := fun k => 𝐐[s, G] i k ^ 2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (hsq.trans_le h.2)

private lemma integrable_projector_mul (s : Fin (d + 1) → ℝ) (i j k l : Fin (d + 1)) :
    Integrable (fun G => 𝐐[s, G] i j * 𝐐[s, G] k l) γ[d + 1, r] := by
  refine Integrable.of_bound ((measurable_projector s i j).mul
    (measurable_projector s k l)).aestronglyMeasurable 1 (ae_of_all _ fun G => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_projector_le_one G i j) (abs_projector_le_one G k l) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- The distance of a diagonal entry from its value given by the full Gram matrix. -/
local notation "δ[" s ", " G ", " i "]" =>
  |𝐐[s, G] i i - (1 + s i * Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹))⁻¹|

theorem integrable_diag_error (s : Fin (d + 1) → ℝ) (hs : ∀ k, 0 ≤ s k) (i : Fin (d + 1)) :
    Integrable (fun G => δ[s, G, i]) γ[d + 1, r] ∧ ∀ G : Fin (d + 1) → Fin r → ℝ,
      δ[s, G, i] ≤ 1 := by
  have hle (G : Fin (d + 1) → Fin r → ℝ) : δ[s, G, i] ≤ 1 := by
    have h := (IsStarProjection.apply_self_mem_and_sum_sq (isStarProjection_one_sub 𝐅[s, G]) i).1
    have hT : 0 ≤ (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹).trace := by
      have h := posSemidef_conjTranspose_mul_self 𝐅[s, G]
      rw [conjTranspose_eq_transpose_of_trivial] at h
      exact h.inv.trace_nonneg
    have h1 : 1 ≤ 1 + s i * (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹).trace :=
      le_add_of_nonneg_right (mul_nonneg (hs i) hT)
    have h2 := inv_le_one_of_one_le₀ h1
    have h3 := inv_nonneg.2 (zero_le_one.trans h1)
    exact abs_sub_le_iff.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  have hF : Measurable fun G : Fin (d + 1) → Fin r → ℝ => 𝐅[s, G] :=
    Measurable.matrix_mul measurable_const (Measurable.of_eval fun a =>
      Measurable.of_eval fun b => (measurable_pi_apply b).comp (measurable_pi_apply a))
  have hT := (TauCeti.measurable_matrix_inv.comp
    (hF.matrix_transpose.matrix_mul hF)).matrix_trace
  refine ⟨Integrable.of_bound ?_ 1 (ae_of_all _ fun G => ?_), hle⟩
  · exact (continuous_abs.measurable.comp ((measurable_projector s i i).sub
      ((measurable_const.add (measurable_const.mul hT)).inv))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hle G

/-- On the good event the leave-one-out Gram matrix of the features is coercive. -/
private lemma le_dotProduct_leaveOneOut (hs0 : 0 < s0) (hs : ∀ k, s k ∈ Set.Icc s0 s1)
    (hc : c = s0 * ((√(d : ℝ) - √(r : ℝ)) / 2) ^ 2) (i : Fin (d + 1))
    {y : Fin d → Fin r → ℝ}
    (hy : ∀ v, ((√(d : ℝ) - √(r : ℝ)) / 2) ^ 2 * (v ⬝ᵥ v) ≤
      (Matrix.of y *ᵥ v) ⬝ᵥ (Matrix.of y *ᵥ v)) (v : Fin r → ℝ) :
    c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((𝐍[s, y, i]) *ᵥ v) := by
  have h := le_dotProduct_gram (G := i.insertNth 0 y) (i := i) hs0.le (fun k => (hs k).1)
    (l := ((√(d : ℝ) - √(r : ℝ)) / 2) ^ 2) (by simpa only [insertNth_rows] using hy) v
  simpa only [insertNth_rows, ← hc] using h

/-- The Hanson-Wright-Chebyshev tail of the leave-one-out quadratic form of a Gaussian row. -/
private lemma measureReal_quadForm_inv_sub_trace_le {N : Matrix (Fin r) (Fin r) ℝ}
    (hN : N.PosDef) (hc0 : 0 < c) (hNc : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v)) {a : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ s1) {η : ℝ} (hη : 0 < η) :
    μ[r].real {x | η ≤ |x ⬝ᵥ ((a • N⁻¹) *ᵥ x) - (a • N⁻¹).trace|} ≤
      2 * s1 ^ 2 * r / (c ^ 2 * η ^ 2) := by
  have h := measure_abs_quadForm_sub_trace_ge_le_pi (ν := fun _ : Fin r => gaussianReal 0 1)
    (fun _ => by simp) (fun _ => integral_sq_gaussianReal_zero_one)
    (fun _ => memLp_id_gaussianReal' 4 (by simp)) le_rfl
    (fun _ => by rw [integral_pow_four_gaussianReal_zero_one, add_zero]) (a • N⁻¹) hη
  have hF : ∑ i, ∑ j, (a • N⁻¹) i j ^ 2 ≤ s1 ^ 2 * (r / c ^ 2) := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have h := sum_sq_inv_le hN hc0 hNc
    rw [Fintype.card_fin] at h
    exact mul_le_mul (pow_le_pow_left₀ ha0 ha 2) h
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [add_zero, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hF zero_le_two).trans_eq ?_
  field_simp

/-- The mean of the distance of a diagonal entry from its value given by the full Gram matrix. -/
theorem integral_diag_error_le (hr : 0 < r) (hrd : r < d) (hs0 : 0 < s0)
    (hs : ∀ k, s k ∈ Set.Icc s0 s1) (hc : c = s0 * ((√(d : ℝ) - √(r : ℝ)) / 2) ^ 2)
    (hp : p = Real.exp (-(√(d : ℝ) - √(r : ℝ)) ^ 2 / 8)) {η : ℝ} (hη : 0 < η)
    (i : Fin (d + 1)) :
    ∫ G, δ[s, G, i] ∂γ[d + 1, r] ≤ η + s1 / c + 2 * s1 ^ 2 * r / (c ^ 2 * η ^ 2) + p := by
  have hD : 0 < √(d : ℝ) - √(r : ℝ) :=
    sub_pos.2 (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.2 hrd))
  have hc0 : 0 < c := hc ▸ mul_pos hs0 (pow_pos (half_pos hD) 2)
  have hs' (k) : s k ∈ Set.Icc 0 s1 := ⟨hs0.le.trans (hs k).1, (hs k).2⟩
  have hs1 : 0 ≤ s1 := (hs' i).1.trans (hs' i).2
  obtain ⟨B, hB, hBp, hgood⟩ := exists_bad_set hr hrd.le
  obtain ⟨hint, hle⟩ := integrable_diag_error s (fun k => (hs' k).1) i (r := r)
  obtain ⟨hint', e⟩ := integral_row_split i hint
  set a := η + s1 / c + 2 * s1 ^ 2 * r / (c ^ 2 * η ^ 2) with ha
  have ha0 : 0 ≤ a := by positivity
  rw [e, ← hp] at *
  refine (integral_prod_le_of_forall_section_le hint' hB ha0 (b := 1) (fun x y => hle _)
    (fun y hy => ?_)).trans (by rw [one_mul]; exact add_le_add le_rfl hBp)
  have hNc := le_dotProduct_leaveOneOut hs0 hs hc i (hgood y hy)
  have hN := posDef_of_le_dotProduct_mulVec (isHermitian_gram _) hc0 hNc
  set C := s i • (𝐍[s, y, i])⁻¹ with hC
  set E : Set (Fin r → ℝ) := {x | η ≤ |x ⬝ᵥ (C *ᵥ x) - C.trace|} with hE
  have hEm : MeasurableSet E := measurableSet_le measurable_const
    (by unfold dotProduct mulVec dotProduct; fun_prop)
  have hEp : μ[r].real E ≤ 2 * s1 ^ 2 * r / (c ^ 2 * η ^ 2) :=
    measureReal_quadForm_inv_sub_trace_le hN hc0 hNc (hs' i).1 (hs' i).2 hη
  have hpt (x : Fin r → ℝ) :
      δ[s, i.insertNth x y, i] ≤ η + s1 / c + E.indicator 1 x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact (hle _).trans (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hdev : |x ⬝ᵥ (C *ᵥ x) - C.trace| ≤ η := (not_le.1 hx).le
      refine abs_projector_diag_sub_le (G := i.insertNth x y) (i := i) hc0 hs' ?_ ?_ ?_
      · simpa only [insertNth_rows] using hN
      · simpa only [insertNth_rows] using hNc
      · simpa only [insertNth_rows, Fin.insertNth_apply_same, ← hC] using hdev
  have hI : Integrable (E.indicator (1 : (Fin r → ℝ) → ℝ)) μ[r] :=
    IntegrableOn.integrable_indicator (integrable_const (1 : ℝ)).integrableOn hEm
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable_const _).add hI) (ae_of_all _ hpt)).trans ?_
  rw [integral_add' (integrable_const _) hI, integral_indicator_one hEm, integral_const,
    probReal_univ]
  rw [one_smul]
  exact add_le_add le_rfl hEp

/-- Scaling the rows by positive variances keeps the Gram matrix invertible. -/
theorem isUnit_det_gram_features {m : Type*} [Fintype m] [DecidableEq m] {s : m → ℝ}
    (hs' : ∀ k, 0 < s k) {G : m → Fin r → ℝ}
    (hG : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det) :
    IsUnit ((𝐅[s, G])ᵀ * 𝐅[s, G]).det := by
    have hinj : Function.Injective (Matrix.of G).mulVec := fun v w h => by
      have h' := congrArg (((Matrix.of G)ᵀ * Matrix.of G)⁻¹ *ᵥ ·)
        (congrArg ((Matrix.of G)ᵀ *ᵥ ·) h)
      simpa only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hG,
        Matrix.one_mul, Matrix.mul_assoc, one_mulVec] using h'
    have hinj' : Function.Injective (𝐅[s, G]).mulVec := fun v w h => by
      refine hinj (funext fun k => ?_)
      have hk := congrFun h k
      simp only [← mulVec_mulVec, mulVec_diagonal] at hk
      exact mul_left_cancel₀ (Real.sqrt_ne_zero'.2 (hs' k)) hk
    have h := Matrix.PosDef.conjTranspose_mul_self _ hinj'
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact (isUnit_iff_isUnit_det _).1 h.isUnit

/-- **A diagonal entry of the projector off anisotropic Gaussian features** is close in mean to
`κ / (sᵢ + κ)`. -/
theorem integral_abs_diag_sub_le (hrd : r < d) (hs0 : 0 < s0)
    (hs : ∀ k, s k ∈ Set.Icc s0 s1) (hκ0 : 0 < κ) (hκ : ∑ k, s k / (s k + κ) = r) {β : ℝ}
    (hβ : ∀ i, ∫ G, δ[s, G, i] ∂γ[d + 1, r] ≤ β) (i : Fin (d + 1)) :
    ∫ G, |𝐐[s, G] i i - κ / (s i + κ)| ∂γ[d + 1, r] ≤ (1 + (s1 / s0) ^ 3) * β := by
  have hs' (k) : 0 < s k := hs0.trans_le (hs k).1
  have ht (k) : (1 + s k / κ)⁻¹ = κ / (s k + κ) := by
    rw [one_add_div hκ0.ne', inv_div, add_comm]
  have hsumt : ∑ k, (1 + s k / κ)⁻¹ = ((d + 1 : ℕ) : ℝ) - r := by
    have e (k) : (1 + s k / κ)⁻¹ = 1 - s k / (s k + κ) := by
      rw [ht, eq_sub_iff_add_eq, ← add_div, add_comm κ]
      rw [div_self (add_pos (hs' k) hκ0).ne']
    simp only [e, Finset.sum_sub_distrib, hκ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hint (k) := (integrable_diag_error s (fun k => (hs' k).le) k (r := r)).1
  have hsumint : Integrable (fun G => (∑ j, δ[s, G, j]) / ((d + 1 : ℕ) : ℝ)) γ[d + 1, r] :=
    (integrable_finsetSum _ fun j _ => hint j).div_const _
  have hpt : ∀ᵐ G ∂γ[d + 1, r], |𝐐[s, G] i i - κ / (s i + κ)| ≤
      δ[s, G, i] + (s1 / s0) ^ 3 * ((∑ j, δ[s, G, j]) / ((d + 1 : ℕ) : ℝ)) := by
    filter_upwards [ae_isUnit_det_gram_gaussianMatrix r (d + 1) (by omega)] with G hG
    have hF := isUnit_det_gram_features (fun k => hs' k) hG
    have htr : ∑ k, 𝐐[s, G] k k = ∑ k, (1 + s k / κ)⁻¹ := by
      rw [hsumt]
      change (𝐐[s, G]).trace = _
      rw [trace_sub, trace_one, trace_gramProjector _ hF, Fintype.card_fin]
      rw [Fintype.card_fin]
    have hT : 0 ≤ (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹).trace := by
      have h := posSemidef_conjTranspose_mul_self 𝐅[s, G]
      rw [conjTranspose_eq_transpose_of_trivial] at h
      exact h.inv.trace_nonneg
    have h := abs_sub_level_le (q := fun k => 𝐐[s, G] k k) (δ := fun k => δ[s, G, k]) hs0 hs
      hT hκ0 htr (fun _ => le_rfl) i
    rwa [ht] at h
  have hK : 0 ≤ (s1 / s0) ^ 3 :=
    pow_nonneg (div_nonneg ((hs' i).le.trans (hs i).2) hs0.le) 3
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((hint i).add (hsumint.const_mul _)) hpt).trans ?_
  rw [integral_add' (hint i) (hsumint.const_mul _), integral_const_mul, integral_div,
    integral_finsetSum _ fun j _ => hint j]
  rw [add_mul, one_mul]
  refine add_le_add (hβ i) (mul_le_mul_of_nonneg_left ?_ hK)
  have hn : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 d.succ_pos
  rw [div_le_iff₀' hn]
  refine (Finset.sum_le_sum fun j _ => hβ j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Changing the sign of one row of `G` changes the sign of the entries of the projector in that
row and column. -/
private lemma integral_projector_mul_eq_zero (s : Fin (d + 1) → ℝ) {i j k l a : Fin (d + 1)}
    (h : (if i = a then (-1 : ℝ) else 1) * (if j = a then -1 else 1) *
      ((if k = a then -1 else 1) * (if l = a then -1 else 1)) = -1) :
    ∫ G, 𝐐[s, G] i j * 𝐐[s, G] k l ∂γ[d + 1, r] = 0 := by
  set ε : Fin (d + 1) → ℝ := fun m => if m = a then -1 else 1 with hε
  have hε2 (m) : ε m * ε m = 1 := by simp only [hε]; split_ifs <;> norm_num
  have hE : (diagonal ε)ᵀ * diagonal ε = 1 := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    simp only [hε2, diagonal_one]
  set Φ : (Fin (d + 1) → Fin r → ℝ) → Fin (d + 1) → Fin r → ℝ :=
    fun G m n => (diagonal ε * Matrix.of G) m n with hΦ
  have hΦ' (G : Fin (d + 1) → Fin r → ℝ) (m n) : Φ G m n = ε m * G m n := by
    simp only [hΦ, diagonal_mul, of_apply]
  have hinv : Function.Involutive Φ := fun G => by
    ext m n
    rw [hΦ', hΦ', ← mul_assoc]
    rw [hε2, one_mul]
  have hΦm : Measurable Φ := Measurable.of_eval fun m => Measurable.of_eval fun n => by
    simp only [hΦ']; fun_prop
  have hmp : MeasurePreserving Φ γ[d + 1, r] γ[d + 1, r] :=
    ⟨hΦm, map_gaussianMatrix_orthogonal_mul (diagonal ε) (by
      rw [diagonal_transpose] at hE ⊢
      exact hE)⟩
  have hemb : MeasurableEmbedding Φ :=
    (⟨hinv.toPerm Φ, hΦm, hΦm⟩ : (Fin (d + 1) → Fin r → ℝ) ≃ᵐ _).measurableEmbedding
  have hQ (G : Fin (d + 1) → Fin r → ℝ) (m n : Fin (d + 1)) :
      𝐐[s, Φ G] m n = ε m * ε n * 𝐐[s, G] m n := by
    have hF : 𝐅[s, Φ G] = diagonal ε * 𝐅[s, G] := by
      ext x y
      simp only [diagonal_mul, of_apply, hΦ']
      ring
    have hgram : (𝐅[s, Φ G])ᵀ * 𝐅[s, Φ G] = (𝐅[s, G])ᵀ * 𝐅[s, G] := by
      rw [hF, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal ε)ᵀ]
      rw [hE, Matrix.one_mul]
    have hP : gramProjector 𝐅[s, Φ G] =
        diagonal ε * gramProjector 𝐅[s, G] * diagonal ε := by
      rw [gramProjector_def, gramProjector_def, hgram, hF]
      rw [transpose_mul (diagonal ε) 𝐅[s, G], diagonal_transpose]
      simp only [Matrix.mul_assoc]
    rw [hP, Matrix.sub_apply, Matrix.sub_apply, mul_diagonal]
    rw [diagonal_mul]
    rcases eq_or_ne m n with rfl | hmn
    · rw [one_apply_eq, mul_right_comm, hε2]
      ring
    · rw [one_apply_ne hmn]
      ring
  have h' : ε i * ε j * (ε k * ε l) = -1 := h
  have key := hmp.integral_comp hemb fun G => 𝐐[s, G] i j * 𝐐[s, G] k l
  have e (G : Fin (d + 1) → Fin r → ℝ) : 𝐐[s, Φ G] i j * 𝐐[s, Φ G] k l =
      -(𝐐[s, G] i j * 𝐐[s, G] k l) := by
    rw [hQ, hQ, mul_mul_mul_comm, h']
    rw [neg_one_mul]
  simp only [e, integral_neg] at key
  linarith

/-- Two distinct off-diagonal positions that are not transposes of each other are separated by a
row sign. -/
private lemma exists_row_sign_eq_neg_one {i j k l : Fin (d + 1)} (hij : i ≠ j)
    (h1 : (k, l) ≠ (i, j)) (h2 : (k, l) ≠ (j, i)) :
    ∃ a, (if i = a then (-1 : ℝ) else 1) * (if j = a then -1 else 1) *
      ((if k = a then -1 else 1) * (if l = a then -1 else 1)) = -1 := by
  by_cases h : i = k ∨ i = l
  · have hj : ¬(j = k ∨ j = l) := by
      rintro hj
      rcases h with h | h <;> rcases hj with hj | hj
      · exact hij (h.trans hj.symm)
      · exact h1 (Prod.ext h.symm hj.symm)
      · exact h2 (Prod.ext hj.symm h.symm)
      · exact hij (h.trans hj.symm)
    rw [not_or] at hj
    exact ⟨j, by simp [hij, Ne.symm hj.1, Ne.symm hj.2]⟩
  · rw [not_or] at h
    exact ⟨i, by simp [Ne.symm hij, Ne.symm h.1, Ne.symm h.2]⟩

/-- In the expansion of the square of the off-diagonal part, only a position and its transpose
pair up. -/
private lemma sum_weighted_integral_projector_mul (s u : Fin (d + 1) → ℝ)
    {q : Fin (d + 1) × Fin (d + 1)} (hq : q ∈ Finset.univ.offDiag) :
    ∑ q' ∈ Finset.univ.offDiag, u q.1 * u q.2 * (u q'.1 * u q'.2) *
        ∫ G, 𝐐[s, G] q.1 q.2 * 𝐐[s, G] q'.1 q'.2 ∂γ[d + 1, r] =
      2 * ((u q.1 * u q.2) ^ 2 * ∫ G, 𝐐[s, G] q.1 q.2 * 𝐐[s, G] q.1 q.2 ∂γ[d + 1, r]) := by
  have hsymm (G : Fin (d + 1) → Fin r → ℝ) (m n : Fin (d + 1)) : 𝐐[s, G] n m = 𝐐[s, G] m n := by
    have h := (isStarProjection_matrix_real_iff _).1 (isStarProjection_one_sub 𝐅[s, G])
    exact congrFun (congrFun h.1 m) n
  have hq' : q.1 ≠ q.2 := (Finset.mem_offDiag.1 hq).2.2
  have hsw : q.swap ∈ Finset.univ.offDiag := by
    rw [Finset.mem_offDiag]
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, hq'.symm⟩
  have hne : q ≠ q.swap := fun h => hq' (congrArg Prod.fst h)
  rw [← Finset.sum_subset (s₁ := {q, q.swap}) (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hq
    · rwa [Finset.mem_singleton.1 hx]), Finset.sum_pair hne]
  · simp only [Prod.fst_swap, Prod.snd_swap, hsymm _ q.1 q.2, mul_comm (u q.2)]
    ring
  · intro x hx hx'
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    obtain ⟨a, ha⟩ := exists_row_sign_eq_neg_one hq' hx'.1 hx'.2
    rw [integral_projector_mul_eq_zero s ha, mul_zero]

/-- The second moment of the off-diagonal part of a quadratic form in the projector. -/
private lemma integral_sq_offDiag_eq (s u : Fin (d + 1) → ℝ) :
    ∫ G, (∑ q ∈ Finset.univ.offDiag, u q.1 * u q.2 * 𝐐[s, G] q.1 q.2) ^ 2 ∂γ[d + 1, r] =
      2 * ∑ i, u i ^ 2 *
        ∫ G, ∑ k : Fin d, u (i.succAbove k) ^ 2 * 𝐐[s, G] i (i.succAbove k) ^ 2 ∂γ[d + 1, r] := by
  set S : Finset (Fin (d + 1) × Fin (d + 1)) := Finset.univ.offDiag with hS
  set w : Fin (d + 1) × Fin (d + 1) → ℝ := fun q => u q.1 * u q.2 with hw
  set I := fun q q' : Fin (d + 1) × Fin (d + 1) =>
    ∫ G, 𝐐[s, G] q.1 q.2 * 𝐐[s, G] q'.1 q'.2 ∂γ[d + 1, r] with hI
  have hint (q q' : Fin (d + 1) × Fin (d + 1)) :=
    integrable_projector_mul s q.1 q.2 q'.1 q'.2 (r := r)
  have hexp : ∫ G, (∑ q ∈ S, w q * 𝐐[s, G] q.1 q.2) ^ 2 ∂γ[d + 1, r] =
      ∑ q ∈ S, ∑ q' ∈ S, w q * w q' * I q q' := by
    simp only [sq, Finset.sum_mul_sum, mul_mul_mul_comm (w _)]
    rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun q' _ =>
      (hint q q').const_mul _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_finsetSum _ fun q' _ => (hint q q').const_mul _]
    exact Finset.sum_congr rfl fun q' _ => integral_const_mul _ _
  have hrow (q) (hq : q ∈ S) : ∑ q' ∈ S, w q * w q' * I q q' = 2 * (w q ^ 2 * I q q) :=
    sum_weighted_integral_projector_mul s u hq
  rw [hexp, Finset.sum_congr rfl hrow, ← Finset.mul_sum]
  congr 1
  rw [hS, Finset.sum_offDiag_univ_fin_succ fun q => w q ^ 2 * I q q]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (k : Fin d) : Integrable (fun G => 𝐐[s, G] i (i.succAbove k) ^ 2) γ[d + 1, r] := by
    simpa only [sq] using integrable_projector_mul s i (i.succAbove k) i (i.succAbove k) (r := r)
  rw [integral_finsetSum _ fun k _ => (h k).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hw, hI, integral_const_mul, ← sq]
  ring

/-- The weight multiplying row `i` in an off-diagonal entry of the projector has squared norm at
most `s₁ / c`. -/
private lemma weight_dotProduct_self_le (hc0 : 0 < c) (hs : ∀ k, s k ∈ Set.Icc 0 s1)
    (i : Fin (d + 1)) {y : Fin d → Fin r → ℝ} (hN : (𝐍[s, y, i]).PosDef)
    (hNc : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((𝐍[s, y, i]) *ᵥ v)) (k : Fin d) :
    (√(s i) • ((𝐍[s, y, i])⁻¹ *ᵥ 𝐅[fun k => s (i.succAbove k), y] k)) ⬝ᵥ
      (√(s i) • ((𝐍[s, y, i])⁻¹ *ᵥ 𝐅[fun k => s (i.succAbove k), y] k)) ≤ s1 / c := by
  set F' := 𝐅[fun k => s (i.succAbove k), y] with hF'
  have h1 := (inv_mulVec_dotProduct_self_le hN hc0 hNc (F' k)).1
  have h2 : F' k ⬝ᵥ ((𝐍[s, y, i])⁻¹ *ᵥ F' k) ≤ 1 := by
    have h := (IsStarProjection.apply_self_mem_and_sum_sq (isStarProjection_one_sub F') k).1.1
    rw [Matrix.sub_apply, one_apply_eq, sub_nonneg, gramProjector_def] at h
    rw [Matrix.mul_assoc] at h
    exact h
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, Real.mul_self_sqrt (hs i).1,
    ← mul_assoc]
  exact (mul_le_mul (hs i).2 (h1.trans (div_le_div_of_nonneg_right h2 hc0.le))
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    ((hs i).1.trans (hs i).2)).trans_eq (mul_one_div _ _)

/-- An off-diagonal entry of the projector is at most, in absolute value, the pairing of row `i`
of `G` with a weight independent of that row. -/
private lemma sq_projector_row_le (i : Fin (d + 1)) {y : Fin d → Fin r → ℝ}
    (hN : (𝐍[s, y, i]).PosDef) (x : Fin r → ℝ) (k : Fin d) :
    𝐐[s, i.insertNth x y] i (i.succAbove k) ^ 2 ≤
      (x ⬝ᵥ (√(s i) • ((𝐍[s, y, i])⁻¹ *ᵥ 𝐅[fun k => s (i.succAbove k), y] k))) ^ 2 := by
  have hrow := (projector_row (s := s) (G := i.insertNth x y) i
    (by simpa only [insertNth_rows] using hN)).2 k
  have hfk : 𝐅[s, i.insertNth x y] (i.succAbove k) =
      𝐅[fun k => s (i.succAbove k), y] k := by
    rw [features_row s (i.insertNth x y), features_row (fun k => s (i.succAbove k)) y,
      Fin.insertNth_apply_succAbove]
  have hsymm : (𝐍[s, y, i])⁻¹ᵀ = (𝐍[s, y, i])⁻¹ := by
    have h := hN.inv.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hval : 𝐅[s, i.insertNth x y] (i.succAbove k) ⬝ᵥ
      ((𝐍[s, y, i])⁻¹ *ᵥ 𝐅[s, i.insertNth x y] i) =
        x ⬝ᵥ (√(s i) • ((𝐍[s, y, i])⁻¹ *ᵥ 𝐅[fun k => s (i.succAbove k), y] k)) := by
    rw [hfk, features_row s (i.insertNth x y) i, Fin.insertNth_apply_same, mulVec_smul]
    rw [dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose, hsymm]
    simp only [dotProduct_smul, dotProduct_comm]
  simp only [insertNth_rows] at hrow
  rw [hrow, neg_sq, mul_pow, hval]
  have hd := (IsStarProjection.apply_self_mem_and_sum_sq
    (isStarProjection_one_sub 𝐅[s, i.insertNth x y]) i).1
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hd.1 hd.2)

/-- The weighted squares of an off-diagonal row of the projector sum to at most `‖u‖²`. -/
private lemma sum_sq_projector_row_le (s u : Fin (d + 1) → ℝ) (i : Fin (d + 1))
    (G : Fin (d + 1) → Fin r → ℝ) :
    ∑ k : Fin d, u (i.succAbove k) ^ 2 * 𝐐[s, G] i (i.succAbove k) ^ 2 ≤ u ⬝ᵥ u := by
  have hU0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hu (m) : u m ^ 2 ≤ u ⬝ᵥ u := by
    rw [sq]
    exact Finset.single_le_sum (f := fun j => u j * u j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ m)
  obtain ⟨h, hsq⟩ :=
    IsStarProjection.apply_self_mem_and_sum_sq (isStarProjection_one_sub 𝐅[s, G]) i
  have h1 : ∑ k : Fin d, 𝐐[s, G] i (i.succAbove k) ^ 2 ≤ 1 := by
    refine le_trans ?_ (hsq.trans_le h.2)
    rw [Fin.sum_univ_succAbove _ i]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (hu _) (sq_nonneg _)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right hU0 h1

/-- Integrating row `i` of `G` over a section on which the leave-one-out Gram matrix is coercive
bounds the weighted squares of the off-diagonal row of the projector by `s₁ ‖u‖² / c`. -/
private lemma integral_row_section_le (u : Fin (d + 1) → ℝ) (i : Fin (d + 1)) (hc0 : 0 < c)
    (hs' : ∀ k, s k ∈ Set.Icc 0 s1) {y : Fin d → Fin r → ℝ} (hN : (𝐍[s, y, i]).PosDef)
    (hNc : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((𝐍[s, y, i]) *ᵥ v)) :
    ∫ x, ∑ k : Fin d, u (i.succAbove k) ^ 2 *
        𝐐[s, i.insertNth x y] i (i.succAbove k) ^ 2 ∂μ[r] ≤ s1 / c * (u ⬝ᵥ u) := by
  have hs1 : 0 ≤ s1 := (hs' i).1.trans (hs' i).2
  set a : Fin d → Fin r → ℝ := fun k =>
    √(s i) • ((𝐍[s, y, i])⁻¹ *ᵥ 𝐅[fun k => s (i.succAbove k), y] k) with ha
  have haa (k : Fin d) : a k ⬝ᵥ a k ≤ s1 / c := weight_dotProduct_self_le hc0 hs' i hN hNc k
  have hgi (k : Fin d) : Integrable (fun x : Fin r → ℝ => u (i.succAbove k) ^ 2 *
      (x ⬝ᵥ a k) ^ 2) μ[r] := by
    simp only [dotProduct_comm _ (a k)]
    exact (memLp_dotProduct_pi_gaussianReal (a k)).integrable_sq.const_mul _
  have hmom (k : Fin d) : ∫ x, (x ⬝ᵥ a k) ^ 2 ∂μ[r] = a k ⬝ᵥ a k := by
    simp only [dotProduct_comm _ (a k), sq]
    exact integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) (integrable_finsetSum _ fun k _ => hgi k)
    (ae_of_all _ fun x => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (sq_projector_row_le i hN x k) (sq_nonneg _))).trans ?_
  rw [integral_finsetSum _ fun k _ => hgi k]
  simp only [integral_const_mul, hmom]
  refine (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (haa k) (sq_nonneg _)).trans ?_
  rw [← Finset.sum_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hs1 hc0.le)
  rw [dotProduct, Fin.sum_univ_succAbove _ i]
  simp only [sq]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

/-- The mean square of a row of the projector, weighted by `u²`. -/
private lemma integral_row_sq_le (hr : 0 < r) (hrd : r < d) (hs0 : 0 < s0)
    (hs : ∀ k, s k ∈ Set.Icc s0 s1) (hc : c = s0 * ((√(d : ℝ) - √(r : ℝ)) / 2) ^ 2)
    (hp : p = Real.exp (-(√(d : ℝ) - √(r : ℝ)) ^ 2 / 8)) (u : Fin (d + 1) → ℝ)
    (i : Fin (d + 1)) :
    ∫ G, ∑ k : Fin d, u (i.succAbove k) ^ 2 * 𝐐[s, G] i (i.succAbove k) ^ 2 ∂γ[d + 1, r] ≤
      (s1 / c + p) * (u ⬝ᵥ u) := by
  have hD : 0 < √(d : ℝ) - √(r : ℝ) :=
    sub_pos.2 (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.2 hrd))
  have hc0 : 0 < c := hc ▸ mul_pos hs0 (pow_pos (half_pos hD) 2)
  have hs' (k) : s k ∈ Set.Icc 0 s1 := ⟨hs0.le.trans (hs k).1, (hs k).2⟩
  have hs1 : 0 ≤ s1 := (hs' i).1.trans (hs' i).2
  obtain ⟨B, hB, hBp, hgood⟩ := exists_bad_set hr hrd.le
  set U := u ⬝ᵥ u with hU
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  set f := fun G : Fin (d + 1) → Fin r → ℝ =>
    ∑ k : Fin d, u (i.succAbove k) ^ 2 * 𝐐[s, G] i (i.succAbove k) ^ 2 with hf
  have hint : Integrable f γ[d + 1, r] := integrable_finsetSum _ fun k _ => by
    refine Integrable.const_mul ?_ _
    simpa only [sq] using integrable_projector_mul s i (i.succAbove k) i (i.succAbove k) (r := r)
  have hle (G : Fin (d + 1) → Fin r → ℝ) : f G ≤ U := sum_sq_projector_row_le s u i G
  obtain ⟨hint', e⟩ := integral_row_split i hint
  rw [e, add_mul]
  refine (integral_prod_le_of_forall_section_le hint' hB (mul_nonneg (div_nonneg hs1 hc0.le) hU0)
    (b := U) (fun x y => hle _) (fun y hy => ?_)).trans
      (add_le_add le_rfl (by rw [mul_comm p, hp]; exact mul_le_mul_of_nonneg_left hBp hU0))
  have hNc := le_dotProduct_leaveOneOut hs0 hs hc i (hgood y hy)
  have hN := posDef_of_le_dotProduct_mulVec (isHermitian_gram _) hc0 hNc
  exact integral_row_section_le u i hc0 hs' hN hNc

/-- **The projector off anisotropic Gaussian features, in any direction.** For `r < d`,
`0 < s₀ ≤ sᵢ ≤ s₁`, `κ` solving `∑ᵢ sᵢ / (sᵢ + κ) = r`, any vector `u` and any `η > 0`, the
mean square error of `uᵀ (1 - P) u` against `∑ᵢ uᵢ² κ / (sᵢ + κ)` is at most
`‖u‖⁴ (2 (1 + (s₁/s₀)³) (η + s₁/c + 2 s₁² r / (c² η²) + p) + 4 (s₁/c + p))`, where
`c = s₀ ((√d - √r) / 2)²` and `p = 2 exp (-(√d - √r)² / 8)`. The dimension is `d + 1`. -/
theorem integral_sq_projector_quadForm_sub_le (hr : 0 < r) (hrd : r < d) (hs0 : 0 < s0)
    (hs : ∀ k, s k ∈ Set.Icc s0 s1) (hκ0 : 0 < κ) (hκ : ∑ k, s k / (s k + κ) = r)
    (hc : c = s0 * ((√(d : ℝ) - √(r : ℝ)) / 2) ^ 2)
    (hp : p = Real.exp (-(√(d : ℝ) - √(r : ℝ)) ^ 2 / 8)) (u : Fin (d + 1) → ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∫ G, (u ⬝ᵥ (𝐐[s, G] *ᵥ u) - ∑ i, u i ^ 2 * (κ / (s i + κ))) ^ 2 ∂γ[d + 1, r] ≤
      (u ⬝ᵥ u) ^ 2 * (2 * ((1 + (s1 / s0) ^ 3) *
        (η + s1 / c + 2 * s1 ^ 2 * r / (c ^ 2 * η ^ 2) + p)) + 4 * (s1 / c + p)) := by
  set β := η + s1 / c + 2 * s1 ^ 2 * r / (c ^ 2 * η ^ 2) + p with hβ
  set U := u ⬝ᵥ u with hU
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hUsq : ∑ i, u i ^ 2 = U := by simp only [hU, dotProduct, sq]
  have hdiag (i) := integral_abs_diag_sub_le (r := r) hrd hs0 hs hκ0 hκ
    (integral_diag_error_le (c := c) (p := p) hr hrd hs0 hs hc hp hη) i
  set t : Fin (d + 1) → ℝ := fun i => κ / (s i + κ) with ht
  set X := fun G : Fin (d + 1) → Fin r → ℝ =>
    ∑ q ∈ Finset.univ.offDiag, u q.1 * u q.2 * 𝐐[s, G] q.1 q.2 with hX
  have hQi (i) : Integrable (fun G => |𝐐[s, G] i i - t i|) γ[d + 1, r] := by
    refine (Integrable.of_bound (measurable_projector s i i).aestronglyMeasurable 1
      (ae_of_all _ fun G => ?_)).sub (integrable_const _) |>.abs
    rw [Real.norm_eq_abs]
    exact abs_projector_le_one G i i
  have hXi : Integrable (fun G => X G ^ 2) γ[d + 1, r] := by
    have h : MemLp X 2 γ[d + 1, r] := memLp_finsetSum _ fun q _ => MemLp.const_mul
      (MemLp.of_bound (measurable_projector s q.1 q.2).aestronglyMeasurable 1
        (ae_of_all _ fun G => by rw [Real.norm_eq_abs]; exact abs_projector_le_one G _ _)) _
    exact h.integrable_sq
  have ht01 (i) : t i ∈ Set.Icc (0 : ℝ) 1 := by
    have h := add_pos (hs0.trans_le (hs i).1) hκ0
    exact ⟨div_nonneg hκ0.le h.le,
      (div_le_one h).2 (le_add_of_nonneg_left (hs0.le.trans (hs i).1))⟩
  have hpt (G : Fin (d + 1) → Fin r → ℝ) :
      (u ⬝ᵥ (𝐐[s, G] *ᵥ u) - ∑ i, u i ^ 2 * t i) ^ 2 ≤
        2 * (U * ∑ i, u i ^ 2 * |𝐐[s, G] i i - t i|) + 2 * X G ^ 2 :=
    sq_dotProduct_mulVec_sub_sum_le u t fun i => by
      have hq := (IsStarProjection.apply_self_mem_and_sum_sq (isStarProjection_one_sub 𝐅[s, G]) i).1
      exact abs_sub_le_iff.2 ⟨by linarith [hq.2, (ht01 i).1], by linarith [hq.1, (ht01 i).2]⟩
  have hsum : Integrable (fun G => ∑ i, u i ^ 2 * |𝐐[s, G] i i - t i|) γ[d + 1, r] :=
    integrable_finsetSum _ fun i _ => (hQi i).const_mul _
  have h1 : ∫ G, ∑ i, u i ^ 2 * |𝐐[s, G] i i - t i| ∂γ[d + 1, r] ≤
      U * ((1 + (s1 / s0) ^ 3) * β) := by
    rw [integral_finsetSum _ fun i _ => (hQi i).const_mul _, ← hUsq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg _)
  have h2 : ∫ G, X G ^ 2 ∂γ[d + 1, r] ≤ 2 * (U * ((s1 / c + p) * U)) := by
    rw [hX, integral_sq_offDiag_eq, ← hUsq, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) zero_le_two
    rw [hUsq]
    exact mul_le_mul_of_nonneg_left
      (integral_row_sq_le (c := c) (p := p) hr hrd hs0 hs hc hp u i) (sq_nonneg _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((hsum.const_mul U).const_mul 2).add (hXi.const_mul 2)) (ae_of_all _ hpt)).trans ?_
  rw [integral_add' ((hsum.const_mul U).const_mul 2) (hXi.const_mul 2), integral_const_mul,
    integral_const_mul, integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hU0) zero_le_two)
    (mul_le_mul_of_nonneg_left h2 zero_le_two)).trans_eq ?_
  ring

end Probability

end LinearRegression.DoubleDescent

end

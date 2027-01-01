/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Complex.RealIdentity
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import Mathlib.Analysis.Calculus.Deriv.Mul
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.RandomPopulation
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesContinuityHalfLine
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.StieltjesTransform
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoAtTopOfRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNorm
import
  LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The spectrum of a product of Gaussian matrices

Let `Y = (X_L / √n_L) ⋯ (X_1 / √n_1)` with independent standard Gaussian matrices
`X_ℓ ∈ ℝ^{n_ℓ × n_{ℓ-1}}` and `K = Yᵀ Y`. As all widths grow with `n₀ / n_ℓ → c_ℓ > 0`,
`tr (K (K + λ)⁻¹) / n₀` converges in mean, for every `λ > 0`, to the unique `m` with `0 ≤ m`,
`c_ℓ m < 1` and `λ m = (1 - m) ∏_ℓ (1 - c_ℓ m)`.

The proof is by induction on the depth: each new layer is a sample covariance matrix whose
population covariance is the product of the previous layers, so no replica or free probability
argument is needed.

## Main results

* `ProbabilityTheory.existsUnique_productEquation`: the limit equation has exactly one solution.
* `ProbabilityTheory.tendsto_integral_abs_trace_resolvent_sub_gaussianProduct`: the limit.
* `ProbabilityTheory.tendsto_integral_abs_trace_resolvent_sub_gaussianProduct_population`: the limit
  for the product applied to a population `H`, with `m = g(λ / ∏ (1 - c m))`.
* `ProbabilityTheory.productEquation_of_mem_slitPlane`: the equation at complex argument.
* `ProbabilityTheory.exists_measure_tendsto_eigenvalues_gaussianProduct`: the limiting eigenvalue
  distribution, thesis (3.4) and (3.5).
* `ProbabilityTheory.exists_measure_Ioi_eq_zero_of_tendsto_eigenvalues_gaussianProduct`: that
  distribution has bounded support.

## References

* R. R. Müller, *On the asymptotic eigenvalue distribution of concatenated vector-valued fading
  channels*, IEEE Transactions on Information Theory 48 (2002): the polynomial equation for the
  Stieltjes transform.
* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, equations (3.10) and (3.11), derived there with replicas.
  Here the equation is proved at negative spectral arguments `z = -λ`.
-/

@[expose] public section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- The product `(X_L / √n_L) ⋯ (X_1 / √n_1)` of the layers `X`, with widths `n`. -/
noncomputable def matrixProduct (n : ℕ → ℕ) : (L : ℕ) →
    (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) → Matrix (Fin (n L)) (Fin (n 0)) ℝ
  | 0, _ => 1
  | L + 1, X => (√(n (L + 1)))⁻¹ •
      (Matrix.of (show Fin (n (L + 1)) → Fin (n L) → ℝ from X (Fin.last L)) *
        matrixProduct n L fun ℓ => X ℓ.castSucc)

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1

/-- A function with `g` antitone and `ν g(ν)` monotone is continuous on `(0, ∞)`. -/
private lemma continuousOn_of_mul_mono {g : ℝ → ℝ}
    (hg : ∀ a b : ℝ, 0 < a → a ≤ b → g b ≤ g a ∧ a * g a ≤ b * g b ∧ g a ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn g (Set.Ioi 0) := by
  have key {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : |g a - g b| ≤ (b - a) / b := by
    have hb := ha.trans_le hab
    obtain ⟨h1, h2, h3⟩ := hg a b ha hab
    rw [abs_of_nonneg (sub_nonneg.2 h1), le_div_iff₀ hb]
    nlinarith [mul_le_of_le_one_right (sub_nonneg.2 hab) h3.2]
  intro x (hx : 0 < x)
  refine ContinuousAt.continuousWithinAt (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  have hlim : Tendsto (fun y => 2 * |y - x| / x) (𝓝 x) (𝓝 0) := by
    have := (((continuous_id.sub continuous_const).abs.const_mul 2).div_const x :
      Continuous fun y : ℝ => 2 * |y - x| / x).tendsto x
    simpa using this
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [lt_mem_nhds (half_lt_self hx)] with y hy
  have hy0 : 0 < y := (half_pos hx).trans hy
  rw [Real.norm_eq_abs]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    refine (key hx h).trans (div_le_div₀ (by linarith) (by linarith) hx h)
  · rw [abs_sub_comm y, abs_of_nonneg (sub_nonneg.2 h)]
    exact (key hy0 h).trans (div_le_div₀ (by linarith) (by linarith) hx le_rfl)

/-- A point below every pole at which `g(λ / ∏ (1 - c m))` is at most `m`. -/
private lemma exists_populationEquation_upper (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    {g : ℝ → ℝ}
    (hg : ∀ a b : ℝ, 0 < a → a ≤ b → g b ≤ g a ∧ a * g a ≤ b * g b ∧ g a ∈ Set.Icc (0 : ℝ) 1)
    {C : ℝ} (hC : ∀ ν, 0 < ν → g ν ≤ C / ν) {lam : ℝ} (hlam : 0 < lam) :
    ∃ u : ℝ, 0 ≤ u ∧ (∀ ℓ < L, c ℓ * u < 1) ∧
      g (lam / ∏ ℓ ∈ Finset.range L, (1 - c ℓ * u)) ≤ u := by
  by_cases h1 : ∀ ℓ < L, c ℓ < 1
  · have hP : 0 < ∏ ℓ ∈ Finset.range L, (1 - c ℓ * 1) :=
      Finset.prod_pos fun ℓ hℓ => by
        rw [mul_one]
        exact sub_pos.2 (h1 ℓ (Finset.mem_range.1 hℓ))
    exact ⟨1, zero_le_one, fun ℓ hℓ => by simpa using h1 ℓ hℓ,
      (hg _ _ (div_pos hlam hP) le_rfl).2.2.2⟩
  push Not at h1
  obtain ⟨i, hi, hi1⟩ := h1
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range L) c
    ⟨i, Finset.mem_range.2 hi⟩
  set M := c j with hM
  have hM1 : 1 ≤ M := hi1.trans (hmax i (Finset.mem_range.2 hi))
  have hM0 : 0 < M := one_pos.trans_le hM1
  -- a point `(1 - δ) / M` with `δ` small
  have hC0 : 0 ≤ C := by
    have h := (hg 1 1 one_pos le_rfl).2.2.1.trans (hC 1 one_pos)
    rwa [div_one] at h
  set δ := min (1 / 2 : ℝ) (lam / (2 * M * (C + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hlam (by positivity))
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hu0 : 0 ≤ (1 - δ) / M := div_nonneg (by linarith) hM0.le
  have hcu : ∀ ℓ < L, c ℓ * ((1 - δ) / M) ≤ 1 - δ := fun ℓ hℓ =>
    (mul_le_mul_of_nonneg_right (hmax ℓ (Finset.mem_range.2 hℓ)) hu0).trans_eq
      (mul_div_cancel₀ _ hM0.ne')
  have hcu1 : ∀ ℓ < L, c ℓ * ((1 - δ) / M) < 1 := fun ℓ hℓ =>
    (hcu ℓ hℓ).trans_lt (by linarith)
  have hP : 0 < ∏ ℓ ∈ Finset.range L, (1 - c ℓ * ((1 - δ) / M)) :=
    Finset.prod_pos fun ℓ hℓ => sub_pos.2 (hcu1 ℓ (Finset.mem_range.1 hℓ))
  have hPle : ∏ ℓ ∈ Finset.range L, (1 - c ℓ * ((1 - δ) / M)) ≤ δ := by
    have hj1 : 1 - c j * ((1 - δ) / M) = δ := by
      rw [← hM, mul_div_cancel₀ _ hM0.ne', sub_sub_cancel]
    rw [← Finset.mul_prod_erase _ _ hj, hj1]
    refine mul_le_of_le_one_right hδ0.le (Finset.prod_le_one₀ (fun ℓ hℓ => ?_) fun ℓ hℓ => ?_)
    · exact (sub_pos.2 (hcu1 ℓ (Finset.mem_range.1 (Finset.mem_of_mem_erase hℓ)))).le
    · exact sub_le_self _ (mul_nonneg
        (hc ℓ (Finset.mem_range.1 (Finset.mem_of_mem_erase hℓ))) hu0)
  refine ⟨(1 - δ) / M, hu0, hcu1, (hC _ (div_pos hlam hP)).trans ?_⟩
  rw [div_div_eq_mul_div]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPle hC0) hlam.le).trans ?_
  rw [div_le_div_iff₀ hlam hM0]
  have h2 : δ * (2 * M * (C + 1)) ≤ lam :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h3 : C * δ * M ≤ lam / 2 := by nlinarith [mul_nonneg hδ0.le hM0.le]
  nlinarith [mul_le_mul_of_nonneg_left hδ1 hlam.le]

/-- **The limit equation of the product with a population transform** `g` has exactly one solution:
`g` antitone with `ν g(ν)` monotone, `0 ≤ g ≤ 1` and `g(ν) ≤ C / ν`. -/
theorem existsUnique_populationEquation (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ) {g : ℝ → ℝ}
    (hg : ∀ a b : ℝ, 0 < a → a ≤ b → g b ≤ g a ∧ a * g a ≤ b * g b ∧ g a ∈ Set.Icc (0 : ℝ) 1)
    {C : ℝ} (hC : ∀ ν, 0 < ν → g ν ≤ C / ν) {lam : ℝ} (hlam : 0 < lam) :
    ∃! m : ℝ, 0 ≤ m ∧ (∀ ℓ < L, c ℓ * m < 1) ∧
      m = g (lam / ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) := by
  set P : ℝ → ℝ := fun m => ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) with hP
  have hPpos {m : ℝ} (hm : ∀ ℓ < L, c ℓ * m < 1) : 0 < P m :=
    Finset.prod_pos fun ℓ hℓ => sub_pos.2 (hm ℓ (Finset.mem_range.1 hℓ))
  have hPanti {x y : ℝ} (hxy : x ≤ y) (hy : ∀ ℓ < L, c ℓ * y < 1) : P y ≤ P x :=
    Finset.prod_le_prod₀ (fun ℓ hℓ => (sub_pos.2 (hy ℓ (Finset.mem_range.1 hℓ))).le)
      fun ℓ hℓ => sub_le_sub_left
        (mul_le_mul_of_nonneg_left hxy (hc ℓ (Finset.mem_range.1 hℓ))) 1
  have hsmall {x y : ℝ} (hxy : x ≤ y) (hy : ∀ ℓ < L, c ℓ * y < 1) :
      ∀ ℓ < L, c ℓ * x < 1 := fun ℓ hℓ =>
    (mul_le_mul_of_nonneg_left hxy (hc ℓ hℓ)).trans_lt (hy ℓ hℓ)
  have hmono {x y : ℝ} (hxy : x ≤ y) (hy : ∀ ℓ < L, c ℓ * y < 1) :
      g (lam / P y) ≤ g (lam / P x) :=
    (hg _ _ (div_pos hlam (hPpos (hsmall hxy hy)))
      (div_le_div_of_nonneg_left hlam.le (hPpos hy) (hPanti hxy hy))).1
  have huniq {x y : ℝ} (hx : x = g (lam / P x)) (hy : y = g (lam / P y))
      (hcy : ∀ ℓ < L, c ℓ * y < 1) : ¬x < y := fun hxy =>
    (lt_irrefl y) ((hy.le.trans ((hmono hxy.le hcy).trans hx.ge)).trans_lt hxy)
  obtain ⟨m, h0, hcm, heq⟩ : ∃ m : ℝ, 0 ≤ m ∧ (∀ ℓ < L, c ℓ * m < 1) ∧ m = g (lam / P m) := by
    obtain ⟨u, hu0, hcu, hgu⟩ := exists_populationEquation_upper L hc hg hC hlam
    have hcont : ContinuousOn (fun m => m - g (lam / P m)) (Set.Icc 0 u) := by
      refine continuousOn_id.sub ((continuousOn_of_mul_mono hg).comp
        (continuousOn_const.div (Continuous.continuousOn (by fun_prop))
          fun m hm => (hPpos (hsmall hm.2 hcu)).ne') fun m hm => ?_)
      exact div_pos hlam (hPpos (hsmall hm.2 hcu))
    have hg0 : 0 ≤ g (lam / P 0) :=
      (hg _ _ (div_pos hlam (hPpos (hsmall hu0 hcu))) le_rfl).2.2.1
    obtain ⟨m, hm, hfm⟩ := intermediate_value_Icc hu0 hcont
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simpa using hg0, sub_nonneg.2 hgu⟩)
    exact ⟨m, hm.1, hsmall hm.2 hcu, sub_eq_zero.1 hfm⟩
  refine ⟨m, ⟨h0, hcm, heq⟩, fun m' hm' => le_antisymm ?_ ?_⟩
  · exact not_lt.1 (huniq heq hm'.2.2 hm'.2.1)
  · exact not_lt.1 (huniq hm'.2.2 heq hcm)

/-- A nonnegative solution of the limit equation is at most `1`. -/
private lemma productEquation_le_one {L : ℕ} {c : ℕ → ℝ} {lam m : ℝ} (hlam : 0 < lam)
    (hcm : ∀ ℓ < L, c ℓ * m < 1)
    (heq : lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) : m ≤ 1 := by
  by_contra h
  push Not at h
  have hP : 0 < ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) :=
    Finset.prod_pos fun ℓ hℓ => sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))
  exact absurd (heq ▸ mul_neg_of_neg_of_pos (sub_neg.2 h) hP)
    (mul_pos hlam (one_pos.trans h)).le.not_gt

/-- **The limit equation of the product** has exactly one solution. -/
theorem existsUnique_productEquation (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃! m : ℝ, 0 ≤ m ∧ (∀ ℓ < L, c ℓ * m < 1) ∧
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) := by
  refine (existsUnique_congr fun m => and_congr_right fun _ => and_congr_right fun hcm => ?_).1
    (existsUnique_populationEquation L hc (g := fun ν => (1 + ν)⁻¹) (C := 1) (fun a b ha hab => ?_)
      (fun ν hν => ?_) hlam)
  · set P := ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)
    have hP : 0 < P := Finset.prod_pos fun ℓ hℓ => sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))
    have h : 1 + lam / P ≠ 0 := by positivity
    rw [← one_div, eq_div_iff h]
    field_simp
    constructor <;> intro H <;> linear_combination H
  · have hb := ha.trans_le hab
    refine ⟨inv_anti₀ (by positivity) (by linarith), ?_, by positivity,
      inv_le_one_of_one_le₀ (by linarith)⟩
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [one_div]
    exact inv_anti₀ hν (le_add_of_nonneg_left zero_le_one)

/-- **The product of `l + u` layers** is the product of the upper `u` layers times the product of
the lower `l` layers. -/
lemma matrixProduct_add (n : ℕ → ℕ) (l : ℕ) : ∀ (u : ℕ)
    (X : ∀ ℓ : Fin (l + u), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ),
    matrixProduct n (l + u) X =
      matrixProduct (fun j => n (l + j)) u (fun ℓ => X (Fin.natAdd l ℓ)) *
        matrixProduct n l fun ℓ => X (Fin.castAdd u ℓ)
  | 0, _ => (Matrix.one_mul _).symm
  | u + 1, X => by
    refine (congrArg (fun M => (√(n (l + u + 1)))⁻¹ • (Matrix.of
      (show Fin (n (l + u + 1)) → Fin (n (l + u)) → ℝ from X (Fin.last (l + u))) * M))
      (matrixProduct_add n l u fun ℓ => X ℓ.castSucc)).trans ?_
    exact ((Matrix.smul_mul _ _ _).trans (congrArg _ (Matrix.mul_assoc _ _ _))).symm

/-- The product of the normalised layers depends continuously on the layers. -/
lemma continuous_matrixProduct (n : ℕ → ℕ) : ∀ L, Continuous (matrixProduct n L)
  | 0 => continuous_const
  | L + 1 => by
    have h1 : Continuous fun X : (∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
        (Matrix.of (show Fin (n (L + 1)) → Fin (n L) → ℝ from X (Fin.last L)) :
          Matrix (Fin (n (L + 1))) (Fin (n L)) ℝ) :=
      continuous_apply (Fin.last L)
    have h2 := (continuous_matrixProduct n L).comp
      (show Continuous fun (X : ∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ)
          (ℓ : Fin L) => X ℓ.castSucc from continuous_pi fun ℓ => continuous_apply ℓ.castSucc)
    exact (h1.matrix_mul h2).fun_const_smul _

/-- The product of the normalised layers is measurable in the layers. -/
lemma measurable_matrixProduct (n : ℕ → ℕ) (L : ℕ) : Measurable (matrixProduct n L) :=
  Measurable.of_eval_matrix _ fun i j =>
    ((continuous_matrixProduct n L).matrix_elem i j).measurable

/-- The law of `L + 1` layers is that of the last layer times that of the first `L`. -/
lemma measurePreserving_split_last (n : ℕ → ℕ) (L : ℕ) :
    MeasurePreserving
      (fun X : (∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
        ((show Fin (n (L + 1)) → Fin (n L) → ℝ from X (Fin.last L)), fun ℓ : Fin L => X ℓ.castSucc))
      Γ[n, L + 1]
      ((Measure.pi fun _ : Fin (n (L + 1)) => Measure.pi fun _ : Fin (n L) =>
        gaussianReal 0 1).prod Γ[n, L]) := by
  have h := measurePreserving_piFinSuccAbove (fun ℓ : Fin (L + 1) =>
    Measure.pi fun _ : Fin (n (ℓ + 1)) => Measure.pi fun _ : Fin (n ℓ) => gaussianReal 0 1)
    (Fin.last L)
  -- `succAbove` of the last index is `castSucc`, but only propositionally
  have key : ∀ e : Fin L → Fin (L + 1), (Fin.last L).succAbove = e →
      MeasurePreserving (fun X : (∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
        (X (Fin.last L), fun j => X (e j))) Γ[n, L + 1]
        ((Measure.pi fun _ : Fin (n (Fin.val (Fin.last L) + 1)) =>
          Measure.pi fun _ : Fin (n (Fin.val (Fin.last L))) => gaussianReal 0 1).prod
          (Measure.pi fun j => Measure.pi fun _ : Fin (n (Fin.val (e j) + 1)) =>
            Measure.pi fun _ : Fin (n (Fin.val (e j))) => gaussianReal 0 1)) := by
    rintro e rfl
    exact h
  exact key Fin.castSucc Fin.succAbove_last

/-- One normalised Gaussian layer has bounded norm with high probability. -/
private lemma exists_tendsto_measureReal_opNorm_layer (n : ℕ → ℕ → ℕ) (L : ℕ)
    {c : ℕ → ℝ} (hc : ∀ ℓ < L + 1, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L + 1, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ))) :
    ∃ B : ℝ, 0 ≤ B ∧ Tendsto (fun k => (Measure.pi fun _ : Fin (n k (L + 1)) =>
        Measure.pi fun _ : Fin (n k L) => gaussianReal 0 1).real
      {z | B < ‖(√(n k (L + 1)))⁻¹ • Matrix.of z‖}) atTop (𝓝 0) := by
  -- `n₀ / n_L` has a positive limit
  obtain ⟨c', hc', hL⟩ : ∃ c' : ℝ, 0 < c' ∧
      Tendsto (fun k => (n k 0 : ℝ) / n k L) atTop (𝓝 c') := by
    rcases L with - | L
    · refine ⟨1, one_pos, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hn0.eventually_gt_atTop 0] with k hk
      rw [div_self (Nat.cast_ne_zero.2 hk.ne')]
    · exact ⟨c L, hc L (by omega), hratio L (by omega)⟩
  have hnL : Tendsto (fun k => (n k L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hn0.atTop_of_tendsto_natCast_div (b := fun k => n k L)
      (inv_pos.2 hc') ((hL.inv₀ hc'.ne').congr fun _ => inv_div _ _))
  set q := c L / c' with hq
  have hq0 : 0 < q := div_pos (hc L (by omega)) hc'
  have hqlim : Tendsto (fun k => (n k L : ℝ) / n k (L + 1)) atTop (𝓝 q) := by
    refine ((hratio L (by omega)).div hL hc'.ne').congr' ?_
    filter_upwards [hn0.eventually_gt_atTop 0] with k hk
    have : (n k 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [Pi.div_apply]
    field_simp
  obtain ⟨D, hD, hbound⟩ := exists_measureReal_l2_opNorm_gaussian_gt_le_exp.{0, 0} (2 / q)
  refine ⟨D * √(2 * q), by positivity, ?_⟩
  have hexp : Tendsto (fun k => D * Real.exp (-(n k L : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hnL).const_mul D
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hexp
  filter_upwards [hqlim.eventually (lt_mem_nhds (half_lt_self hq0)),
    hqlim.eventually (gt_mem_nhds (show q < 2 * q by linarith)), hnL.eventually_gt_atTop 0]
    with k h1 h2 hpos
  have hm : 0 < (n k (L + 1) : ℝ) := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h => ?_
    rw [← h, div_zero] at h1
    linarith
  have hcard : (Fintype.card (Fin (n k (L + 1))) : ℝ) ≤
      2 / q * Fintype.card (Fin (n k L)) := by
    rw [Fintype.card_fin, Fintype.card_fin, div_mul_eq_mul_div, le_div_iff₀ hq0]
    rw [lt_div_iff₀ hm] at h1
    linarith
  have h := hbound (Fin (n k L)) (Fin (n k (L + 1))) hcard
  rw [Fintype.card_fin] at h
  refine (measureReal_mono fun z hz => ?_).trans h
  rw [Set.mem_ofPred_eq, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_eq_div, lt_div_iff₀ (Real.sqrt_pos.2 hm)] at hz
  refine lt_of_le_of_lt ?_ hz
  rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hD.le
  rw [div_lt_iff₀ hm] at h2
  linarith

/-- **The norm of a product of Gaussian layers is bounded with high probability** in the
proportional regime. -/
theorem exists_tendsto_measureReal_opNorm_matrixProduct (n : ℕ → ℕ → ℕ) (L : ℕ)
    {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ))) :
    ∃ C : ℝ, 0 ≤ C ∧ Tendsto (fun k => (Γ[n k, L]).real
      {X | C < ‖matrixProduct (n k) L X‖}) atTop (𝓝 0) := by
  induction L with
  | zero =>
    refine ⟨1, zero_le_one, tendsto_const_nhds.congr fun k => ?_⟩
    have : {X : ∀ ℓ : Fin 0, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ |
        1 < ‖matrixProduct (n k) 0 X‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun X hX => ?_
      have h1 : ‖(1 : Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)‖ ≤ 1 := by
        rcases isEmpty_or_nonempty (Fin (n k 0)) with h | h
        · simp [Subsingleton.elim (1 : Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ) 0]
        · exact norm_one.le
      exact absurd hX h1.not_gt
    simp [this]
  | succ L ih =>
    obtain ⟨C, hC0, hC⟩ := ih (fun ℓ hℓ => hc ℓ (by omega)) fun ℓ hℓ => hratio ℓ (by omega)
    obtain ⟨B, hB0, hB⟩ := exists_tendsto_measureReal_opNorm_layer n L hc hn0 hratio
    refine ⟨B * C, mul_nonneg hB0 hC0, squeeze_zero (fun _ => measureReal_nonneg)
      (fun k => ?_) (by simpa using hB.add hC)⟩
    set P := Measure.pi fun _ : Fin (n k (L + 1)) => Measure.pi fun _ : Fin (n k L) =>
      gaussianReal 0 1 with hP
    set U := {z : Fin (n k (L + 1)) → Fin (n k L) → ℝ |
      B < ‖(√(n k (L + 1)))⁻¹ • Matrix.of z‖} with hU
    set V := {X : ∀ ℓ : Fin L, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ |
      C < ‖matrixProduct (n k) L X‖} with hV
    have hsplit := measurePreserving_split_last (n k) L
    have hsub : {X | B * C < ‖matrixProduct (n k) (L + 1) X‖} ⊆
        (fun X => ((show Fin (n k (L + 1)) → Fin (n k L) → ℝ from X (Fin.last L)),
          fun ℓ : Fin L => X ℓ.castSucc)) ⁻¹' (U ×ˢ Set.univ ∪ Set.univ ×ˢ V) := by
      intro X hX
      change B * C < _ at hX
      by_contra h
      simp only [Set.preimage_union, Set.mem_union, Set.mem_preimage, Set.mem_prod, Set.mem_univ,
        and_true, true_and, not_or, hU, hV, Set.mem_ofPred_eq, not_lt] at h
      refine hX.not_ge ?_
      rw [matrixProduct, ← Matrix.smul_mul]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h.1 h.2 (norm_nonneg _) hB0)
    refine (measureReal_mono hsub).trans ?_
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply
      hsplit.aemeasurable _)).trans ?_
    rw [hsplit.map_eq]
    refine (measureReal_union_le _ _).trans_eq ?_
    rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, mul_one,
      one_mul]
    simp only [hU, hV, hP, Matrix.smul_of]

/-- `(B zᵢ)` with `B = Yᵀ` are the rows of the next layer times `Y = P H`. -/
private lemma transpose_mul_matrixProduct_succ (n : ℕ → ℕ) (L : ℕ)
    (X : ∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ)
    (H : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (Y : Matrix (Fin (n L)) (Fin (n 0)) ℝ)
    (hY : Y = matrixProduct n L (fun ℓ => X ℓ.castSucc) * H) :
    (matrixProduct n (L + 1) X * H)ᵀ * (matrixProduct n (L + 1) X * H) =
      (Fintype.card (Fin (n (L + 1))) : ℝ)⁻¹ • ∑ i, vecMulVec
        (Yᵀ *ᵥ (show Fin (n (L + 1)) → Fin (n L) → ℝ from X (Fin.last L)) i)
        (Yᵀ *ᵥ (show Fin (n (L + 1)) → Fin (n L) → ℝ from X (Fin.last L)) i) := by
  set Z : Matrix (Fin (n (L + 1))) (Fin (n L)) ℝ :=
    Matrix.of (show Fin (n (L + 1)) → Fin (n L) → ℝ from X (Fin.last L)) with hZ
  have h : matrixProduct n (L + 1) X * H = (√(n (L + 1)))⁻¹ • (Z * Y) := by
    rw [matrixProduct, hY, Matrix.smul_mul, Matrix.mul_assoc]
  have hc : (√(n (L + 1) : ℝ))⁻¹ * (√(n (L + 1) : ℝ))⁻¹ = (n (L + 1) : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [h, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, Fintype.card_fin]
  congr 1
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, vecMulVec_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The integral over `L + 1` layers as an iterated integral over the first `L` and the last. -/
private lemma integral_abs_trace_resolvent_matrixProduct_succ (n : ℕ → ℕ) (L : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (m : ℝ) (H : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) :
    ∫ X, |((matrixProduct n (L + 1) X * H)ᵀ * (matrixProduct n (L + 1) X * H) *
          ((matrixProduct n (L + 1) X * H)ᵀ * (matrixProduct n (L + 1) X * H) +
            lam • 1)⁻¹).trace / n 0 - m| ∂Γ[n, L + 1] =
      ∫ ω, ∫ z, |(((Fintype.card (Fin (n (L + 1))) : ℝ)⁻¹ • ∑ i, vecMulVec
              ((matrixProduct n L ω * H)ᵀ *ᵥ z i) ((matrixProduct n L ω * H)ᵀ *ᵥ z i)) *
            (((Fintype.card (Fin (n (L + 1))) : ℝ)⁻¹ • ∑ i, vecMulVec
              ((matrixProduct n L ω * H)ᵀ *ᵥ z i) ((matrixProduct n L ω * H)ᵀ *ᵥ z i)) +
                lam • 1)⁻¹).trace / Fintype.card (Fin (n 0)) - m|
        ∂(Measure.pi fun _ : Fin (n (L + 1)) => Measure.pi fun _ : Fin (n L) => gaussianReal 0 1)
        ∂Γ[n, L] := by
  set K : (Fin (n (L + 1)) → Fin (n L) → ℝ) × (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) →
      Matrix (Fin (n 0)) (Fin (n 0)) ℝ := fun q =>
    (Fintype.card (Fin (n (L + 1))) : ℝ)⁻¹ • ∑ i, vecMulVec
      ((matrixProduct n L q.2 * H)ᵀ *ᵥ q.1 i) ((matrixProduct n L q.2 * H)ᵀ *ᵥ q.1 i) with hK
  have hKpsd (q) : (K q).PosSemidef := posSemidef_smul_sum_vecMulVec (by positivity) _
  have hKc : Continuous K := by
    have hz (i : Fin (n (L + 1))) : Continuous fun q : (Fin (n (L + 1)) → Fin (n L) → ℝ) ×
        (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) => (matrixProduct n L q.2 * H)ᵀ *ᵥ q.1 i :=
      ((((continuous_matrixProduct n L).comp continuous_snd).matrix_mul
        continuous_const).matrix_transpose).matrix_mulVec
        ((continuous_apply i).comp continuous_fst)
    exact (continuous_finsetSum _ fun i _ => (hz i).matrix_vecMulVec (hz i)).fun_const_smul _
  set G := fun q => |(K q * (K q + lam • 1)⁻¹).trace / Fintype.card (Fin (n 0)) - m| with hG
  have hGc : Continuous G := ((((hKc.matrix_mul (continuous_inv_add_smul_one hKc hKpsd
    hlam)).matrix_trace).div_const _).sub continuous_const).abs
  have hGi : Integrable G ((Measure.pi fun _ : Fin (n (L + 1)) => Measure.pi fun _ : Fin (n L) =>
      gaussianReal 0 1).prod Γ[n, L]) := by
    refine Integrable.of_bound hGc.aestronglyMeasurable (1 + |m|) (ae_of_all _ fun q => ?_)
    have h := (hKpsd q).trace_mul_inv_add_smul_one_div_card_mem_Icc hlam
    rw [hG, Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg h.1).trans_le h.2) le_rfl)
  have hsplit := measurePreserving_split_last n L
  change _ = ∫ ω, ∫ z, G (z, ω) ∂_ ∂_
  rw [← integral_prod_symm G hGi, ← hsplit.map_eq]
  erw [integral_map hsplit.aemeasurable hGc.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [hG, hK, Fintype.card_fin]
  rw [transpose_mul_matrixProduct_succ n L X H _ rfl]
  simp only [Fintype.card_fin]

/-- **One layer**: if the spectrum of the first `L` layers, applied to `H`, converges at every
  `ν > 0` to `m₀(ν)`,
then that of the `L + 1` layers converges to `m = m₀(λ / (1 - c m))`. -/
private lemma tendsto_abs_trace_resolvent_sub_succ (n : ℕ → ℕ → ℕ) (L : ℕ)
    {c : ℕ → ℝ} (hc : ∀ ℓ < L + 1, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L + 1, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    {H : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ} {h : ℝ} (hH : ∀ k, ‖H k‖ ≤ h)
    {m0 : ℝ → ℝ} (hm0 : ∀ ν, 0 < ν → Tendsto (fun k => ∫ X,
      |((matrixProduct (n k) L X * H k)ᵀ * (matrixProduct (n k) L X * H k) *
        ((matrixProduct (n k) L X * H k)ᵀ * (matrixProduct (n k) L X * H k) +
          ν • 1)⁻¹).trace / n k 0 - m0 ν| ∂Γ[n k, L]) atTop (𝓝 0))
    {lam m : ℝ} (hlam : 0 < lam) (hcm : c L * m < 1) (hm : m = m0 (lam / (1 - c L * m))) :
    Tendsto (fun k => ∫ X, |((matrixProduct (n k) (L + 1) X * H k)ᵀ *
            (matrixProduct (n k) (L + 1) X * H k) *
          ((matrixProduct (n k) (L + 1) X * H k)ᵀ * (matrixProduct (n k) (L + 1) X * H k) +
            lam • 1)⁻¹).trace / n k 0 - m| ∂Γ[n k, L + 1]) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_tendsto_measureReal_opNorm_matrixProduct n L
    (fun ℓ hℓ => hc ℓ (by omega)) hn0 fun ℓ hℓ => hratio ℓ (by omega)
  set B : ∀ k, (∀ ℓ : Fin L, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) →
      Fin (n k 0) → Fin (n k L) → ℝ := fun k ω i j => (matrixProduct (n k) L ω * H k) j i with hB
  have hBm (k : ℕ) : Continuous (B k) := continuous_pi fun i => continuous_pi fun j =>
    ((continuous_matrixProduct (n k) L).matrix_mul continuous_const).matrix_elem j i
  have hBB (k : ℕ) (ω) : Matrix.of (B k ω) * (Matrix.of (B k ω))ᵀ =
      (matrixProduct (n k) L ω * H k)ᵀ * (matrixProduct (n k) L ω * H k) := rfl
  have hcL := hc L (by omega)
  have hnL := hn0.atTop_of_tendsto_natCast_div (b := fun k => n k (L + 1)) (inv_pos.2 hcL)
    (((hratio L (by omega)).inv₀ hcL.ne').congr fun _ => inv_div _ _)
  have hh : 0 ≤ h := (norm_nonneg _).trans (hH 0)
  have hbad : Tendsto (fun k => (Γ[n k, L]).real
      {ω | (C * h) ^ 2 < ‖Matrix.of (B k ω) * (Matrix.of (B k ω))ᵀ‖}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => measureReal_mono fun ω hω => ?_) hC
    change (C * h) ^ 2 < _ at hω
    rw [hBB, ← conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self,
      ← sq] at hω
    have hlt := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hω
    by_contra hcon
    exact hlt.not_ge ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (not_lt.1 hcon) (hH k) (norm_nonneg _) hC0))
  have hlim := tendsto_integral_abs_trace_resolvent_sub_of_random_population
    (d := fun k => Fin (n k 0)) (τ := fun k => Fin (n k L)) (ι := fun k => Fin (n k (L + 1)))
    (μ := fun k => Γ[n k, L]) (B := B) (ρ := fun _ _ _ => gaussianReal 0 1) (κ := 0) (s := (C *
      h) ^ 2)
    (c := c L) (m := m) (m0 := m0) (lam := lam) (fun _ _ _ => integral_id_gaussianReal)
    (fun _ _ _ => integral_sq_gaussianReal_zero_one)
    (fun _ _ _ => memLp_id_gaussianReal 4) le_rfl
    (fun _ _ _ => by rw [integral_pow_four_gaussianReal_zero_one, add_zero])
    (fun k => (hBm k).measurable)
    (fun ν hν => by simpa only [hBB, Fintype.card_fin] using hm0 ν hν) hbad hlam
    (hc L (by omega)) (by simpa using hnL) (by simpa using hratio L (by omega)) hcm hm
  refine hlim.congr fun k => ?_
  exact (integral_abs_trace_resolvent_matrixProduct_succ (n k) L hlam m (H k)).symm

/-- The limit of the transform of bounded populations `Hᵀ H`. -/
private lemma population_transform_properties (n : ℕ → ℕ → ℕ)
    {H : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ} {h : ℝ} (hH : ∀ k, ‖H k‖ ≤ h) {g : ℝ → ℝ}
    (hg : ∀ ν, 0 < ν → Tendsto (fun k => ((H k)ᵀ * H k *
      ((H k)ᵀ * H k + ν • 1)⁻¹).trace / (n k 0 : ℝ)) atTop (𝓝 (g ν))) :
    (∀ a b : ℝ, 0 < a → a ≤ b → g b ≤ g a ∧ a * g a ≤ b * g b ∧ g a ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ ν, 0 < ν → g ν ≤ h ^ 2 / ν := by
  have hBB (k : ℕ) : Matrix.of (fun i j => H k j i) * (Matrix.of fun i j => H k j i)ᵀ =
      (H k)ᵀ * H k := rfl
  refine ⟨fun a b ha hab => ?_, fun ν hν => le_of_tendsto (hg ν hν) (.of_forall fun k => ?_)⟩
  · refine limit_population_properties (Ω := fun _ => Unit) (μ := fun _ => Measure.dirac ())
      (d := fun k => Fin (n k 0)) (τ := fun k => Fin (n k 0))
      (B := fun k _ i j => H k j i) (fun _ => measurable_const) (m0 := g) (fun ν hν => ?_) ha hab
    have hlim := ((hg ν hν).sub_const (g ν)).abs
    rw [sub_self, abs_zero] at hlim
    simpa only [integral_dirac, hBB, Fintype.card_fin] using hlim
  · have hh : 0 ≤ h := (norm_nonneg _).trans (hH 0)
    have hS : ‖(H k)ᵀ * H k‖ ≤ h ^ 2 := by
      have e := l2_opNorm_conjTranspose_mul_self (H k)
      rw [conjTranspose_eq_transpose_of_trivial] at e
      rw [e, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hH k) 2
    have hpsd : ((H k)ᵀ * H k).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_conjTranspose_mul_self (H k)
    have hinv := hpsd.l2_opNorm_inv_add_smul_one_le hν
    rcases Nat.eq_zero_or_pos (n k 0) with h0 | h0
    · have hz : (n k 0 : ℝ) = 0 := by exact_mod_cast h0
      rw [hz, div_zero]
      positivity
    rw [div_le_iff₀ (Nat.cast_pos.2 h0)]
    refine (le_abs_self _).trans ((abs_trace_mul_le _ _).trans ?_)
    rw [Fintype.card_fin, mul_comm, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hS hinv (norm_nonneg _) (sq_nonneg h)) (Nat.cast_nonneg _)

/-- **The spectrum of a product of Gaussian matrices applied to a population.** Let all widths grow
with `n₀ / n_(ℓ+1) → c_ℓ > 0`, let `‖H‖` be bounded and let
`tr (Σ (Σ + ν)⁻¹) / n₀ → g(ν)` for every `ν > 0`, where `Σ = Hᵀ H`. If `m ≥ 0` with `c_ℓ m < 1`
solves `m = g(λ / ∏_ℓ (1 - c_ℓ m))`, then `tr (K (K + λ)⁻¹) / n₀ → m` in mean, where
`K = (Y H)ᵀ (Y H)`. -/
theorem tendsto_integral_abs_trace_resolvent_sub_gaussianProduct_population (n : ℕ → ℕ → ℕ)
    (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    {H : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ} {h : ℝ} (hH : ∀ k, ‖H k‖ ≤ h) {g : ℝ → ℝ}
    (hg : ∀ ν, 0 < ν → Tendsto (fun k => ((H k)ᵀ * H k *
      ((H k)ᵀ * H k + ν • 1)⁻¹).trace / (n k 0 : ℝ)) atTop (𝓝 (g ν)))
    {lam m : ℝ} (hlam : 0 < lam) (hm0 : 0 ≤ m) (hcm : ∀ ℓ < L, c ℓ * m < 1)
    (heq : m = g (lam / ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m))) :
    Tendsto (fun k => ∫ X, |((matrixProduct (n k) L X * H k)ᵀ * (matrixProduct (n k) L X * H k) *
          ((matrixProduct (n k) L X * H k)ᵀ * (matrixProduct (n k) L X * H k) +
            lam • 1)⁻¹).trace / n k 0 - m| ∂Γ[n k, L]) atTop (𝓝 0) := by
  have hprop := population_transform_properties n hH hg
  induction L generalizing lam m with
  | zero =>
    rw [Finset.prod_range_zero, div_one] at heq
    have hlim := (hg lam hlam).sub_const m
    rw [← heq, sub_self] at hlim
    have := hlim.abs
    rw [abs_zero] at this
    refine this.congr fun k => ?_
    simp [matrixProduct]
  | succ L ih =>
    have hcL := fun ℓ (hℓ : ℓ < L) => hc ℓ (Nat.lt_succ_of_lt hℓ)
    have hex (ν : ℝ) : ∃ m' : ℝ, 0 < ν → 0 ≤ m' ∧ (∀ ℓ < L, c ℓ * m' < 1) ∧
        m' = g (ν / ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m')) := by
      by_cases hν : 0 < ν
      · obtain ⟨m', hm', -⟩ := existsUnique_populationEquation L (fun ℓ hℓ => (hcL ℓ hℓ).le)
          hprop.1 hprop.2 hν
        exact ⟨m', fun _ => hm'⟩
      · exact ⟨0, fun h => absurd h hν⟩
    choose m0 hm0' using hex
    have hcLm : c L * m < 1 := hcm L L.lt_succ_self
    have hν : 0 < lam / (1 - c L * m) := div_pos hlam (sub_pos.2 hcLm)
    refine tendsto_abs_trace_resolvent_sub_succ n L hc hn0 hratio hH (m0 := m0) (fun ν hν => ?_)
      hlam hcLm ?_
    · obtain ⟨h0, h2, h3⟩ := hm0' ν hν
      exact ih hcL (fun ℓ hℓ => hratio ℓ (Nat.lt_succ_of_lt hℓ)) hν h0 h2 h3
    · refine (existsUnique_populationEquation L (fun ℓ hℓ => (hcL ℓ hℓ).le) hprop.1 hprop.2
        hν).unique ⟨hm0, fun ℓ hℓ => hcm ℓ (Nat.lt_succ_of_lt hℓ), ?_⟩ (hm0' _ hν)
      rw [div_div, mul_comm (1 - c L * m), ← Finset.prod_range_succ]
      exact heq

/-- **The spectrum of a product of Gaussian matrices** (Müller 2002; thesis (3.10)). Let all widths
grow with `n₀ / n_(ℓ+1) → c_ℓ > 0`, and let `m ≥ 0` with `c_ℓ m < 1` solve
`λ m = (1 - m) ∏_ℓ (1 - c_ℓ m)`. Then `tr (K (K + λ)⁻¹) / n₀ → m` in mean, `K = Yᵀ Y`. -/
theorem tendsto_integral_abs_trace_resolvent_sub_gaussianProduct (n : ℕ → ℕ → ℕ) (L : ℕ)
    {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    {lam m : ℝ} (hlam : 0 < lam) (hm0 : 0 ≤ m) (hcm : ∀ ℓ < L, c ℓ * m < 1)
    (heq : lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) :
    Tendsto (fun k => ∫ X, |((matrixProduct (n k) L X)ᵀ * matrixProduct (n k) L X *
          ((matrixProduct (n k) L X)ᵀ * matrixProduct (n k) L X + lam • 1)⁻¹).trace / n k 0 - m|
        ∂Γ[n k, L]) atTop (𝓝 0) := by
  have hP : 0 < ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) :=
    Finset.prod_pos fun ℓ hℓ => sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))
  have h := tendsto_integral_abs_trace_resolvent_sub_gaussianProduct_population n L hc hn0 hratio
    (H := fun _ => 1) (h := 1) (fun k => ?_) (g := fun ν => (1 + ν)⁻¹) (fun ν hν => ?_)
    hlam hm0 hcm ?_
  · simpa only [Matrix.mul_one] using h
  · rcases isEmpty_or_nonempty (Fin (n k 0)) with h0 | h0
    · rw [Subsingleton.elim (1 : Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ) 0, norm_zero]
      exact zero_le_one
    · exact norm_one.le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn0.eventually_gt_atTop 0] with k hk
    have h1 : (1 : ℝ) + ν ≠ 0 := by positivity
    have hinv : ((1 : Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ) + ν • 1)⁻¹ = (1 + ν)⁻¹ • 1 := by
      refine inv_eq_right_inv ?_
      rw [Matrix.mul_smul, Matrix.mul_one, show (1 : Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ) +
        ν • 1 = (1 + ν) • 1 by rw [add_smul, one_smul], smul_smul, inv_mul_cancel₀ h1, one_smul]
    have hk' : (n k 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp [hinv, trace_smul, hk']
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_add, mul_one, mul_div_assoc', mul_comm m lam, heq, mul_div_cancel_right₀ _ hP.ne',
      add_sub_cancel]

/-- `∫ (x + λ)⁻¹` against the eigenvalue distribution of `M`, through `tr (M (M + λ)⁻¹)`. -/
private lemma integral_inv_add_empirical {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, (x + lam)⁻¹ ∂(TauCeti.Probability.empiricalFiniteMeasure hM.isHermitian.eigenvalues
        : Measure ℝ)
      = (1 - (M * (M + lam • 1)⁻¹).trace / Fintype.card ι) / lam := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ i, (hM.isHermitian.eigenvalues i + lam)⁻¹
      = (1 - hM.isHermitian.eigenvalues i / (hM.isHermitian.eigenvalues i + lam)) / lam :=
    fun i => by
      have := (add_pos_of_nonneg_of_pos (hM.eigenvalues_nonneg i) hlam).ne'
      field_simp
      ring
  rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    hM.trace_mul_inv_add_smul_one hlam, smul_eq_mul, Finset.sum_congr rfl fun i _ => h i,
    ← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

private lemma ae_nonneg_empirical {ι : Type*} [Fintype ι] {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    ∀ᵐ x ∂(TauCeti.Probability.empiricalFiniteMeasure s : Measure ℝ), 0 ≤ x := by
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, ae_iff]
  simp [hs]

/-- The solutions of the limit equation satisfy `1 - m(λ) → 1` as `λ → ∞`: no mass escapes. -/
private lemma tendsto_mul_one_sub_productEquation (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 < c ℓ)
    {m : ℝ → ℝ} (hm : ∀ lam : ℝ, 0 < lam → 0 ≤ m lam ∧ (∀ ℓ < L, c ℓ * m lam < 1) ∧
      lam * m lam = (1 - m lam) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m lam)) :
    Tendsto (fun lam => lam * ((1 - m lam) / lam)) atTop (𝓝 1) := by
  have hm0 : Tendsto m atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop 0] with lam hlam using (hm lam hlam).1
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    obtain ⟨h0, h1, h2⟩ := hm lam hlam
    have hle := productEquation_le_one hlam h1 h2
    have hb : (1 - m lam) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m lam) ≤ 1 := by
      have hf0 : ∀ ℓ ∈ Finset.range L, 0 ≤ 1 - c ℓ * m lam := fun ℓ hℓ =>
        sub_nonneg.2 (h1 ℓ (Finset.mem_range.1 hℓ)).le
      refine (mul_le_of_le_one_left (Finset.prod_nonneg hf0) (by linarith)).trans
        (Finset.prod_le_one₀ hf0 fun ℓ hℓ => ?_)
      exact sub_le_self _ (mul_nonneg (hc ℓ (Finset.mem_range.1 hℓ)).le h0)
    rw [inv_eq_one_div, le_div_iff₀' hlam]
    linarith
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hm0
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  field_simp

/-- **The product equation at complex argument**, Zavatone-Veth (3.10): a measure on `[0, ∞)`
whose Stieltjes transform solves the equation on the positive reals solves it on the slit plane. -/
theorem productEquation_of_mem_slitPlane {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (h0 : ∀ᵐ x ∂ρ, 0 ≤ x) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ x, (x + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    let m := 1 - z * ∫ x, (z + (x : ℂ))⁻¹ ∂ρ
    z * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) := by
  intro m
  have hG := differentiableOn_integral_inv_add_slitPlane h0
  set M : ℂ → ℂ := fun w => 1 - w * ∫ x, (w + (x : ℂ))⁻¹ ∂ρ with hM
  have hMd : DifferentiableOn ℂ M Complex.slitPlane :=
    (differentiableOn_const _).sub (differentiableOn_id.mul hG)
  have hA : DifferentiableOn ℂ (fun w => w * M w) Complex.slitPlane := differentiableOn_id.mul hMd
  have hB : DifferentiableOn ℂ (fun w => (1 - M w) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * M w))
      Complex.slitPlane :=
    ((differentiableOn_const _).sub hMd).mul (DifferentiableOn.fun_finsetProd fun ℓ _ =>
      (differentiableOn_const _).sub (hMd.const_mul _))
  refine AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq (hA.analyticOnNhd Complex.isOpen_slitPlane)
    (hB.analyticOnNhd Complex.isOpen_slitPlane) (fun t ht => ?_) hz
  obtain ⟨r, ⟨hr0, hr1, hr⟩, -⟩ := existsUnique_productEquation L hc ht
  have hMt : M t = (r : ℂ) := by
    have hint : ∫ x, ((t : ℂ) + (x : ℂ))⁻¹ ∂ρ = (((1 - r) / t : ℝ) : ℂ) := by
      rw [← h t r ht hr0 hr1 hr, ← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun x => by simp [add_comm])
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [hM, hint]
    push_cast
    field_simp
    ring
  simp only [hMt]
  exact_mod_cast hr

/-- The distance of an empirical spectral integral to a constant is integrable. -/
private lemma integrable_norm_integral_empirical_sub (n : ℕ → ℕ → ℕ) (L k : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f) (hf1 : ∀ x, ‖f x‖ ≤ 1) (a : ℝ) :
    Integrable (fun X => ‖∫ x, f x ∂(TauCeti.Probability.empiricalFiniteMeasure
      (isHermitian_conjTranspose_mul_self (matrixProduct (n k) L X)).eigenvalues : Measure ℝ)
      - a‖) (Γ[n k, L]) := by
  have hev : ∀ i, Measurable fun X =>
      (isHermitian_conjTranspose_mul_self (matrixProduct (n k) L X)).eigenvalues i := fun i => by
    refine Matrix.IsHermitian.measurable_eigenvalues
      (fun X => isHermitian_conjTranspose_mul_self (matrixProduct (n k) L X)) (fun i j => ?_) i
    have h := continuous_matrixProduct (n k) L
    exact ((h.matrix_transpose.matrix_mul h).matrix_elem i j).measurable
  have hm : Measurable fun X => ∫ x, f x ∂(TauCeti.Probability.empiricalFiniteMeasure
      (isHermitian_conjTranspose_mul_self (matrixProduct (n k) L X)).eigenvalues : Measure ℝ) := by
    simp only [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
      smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => hf.measurable.comp (hev i))
  refine .of_bound (hm.sub_const a).norm.aestronglyMeasurable (1 + ‖a‖) (.of_forall fun X => ?_)
  rw [norm_norm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass, norm_smul,
    norm_inv, Real.norm_natCast]
  refine inv_mul_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact (norm_sum_le_of_le _ fun i _ => hf1 _).trans_eq (by simp)

/-- **The limit of the spectrum has bounded support**: every probability measure to which the
eigenvalue distribution of `Yᵀ Y` converges weakly, in mean, gives no mass to some `(R, ∞)`. -/
theorem exists_measure_Ioi_eq_zero_of_tendsto_eigenvalues_gaussianProduct (n : ℕ → ℕ → ℕ)
    (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hlim : ∀ f : ℝ → ℝ, Continuous f → ∀ C : ℝ, (∀ x, ‖f x‖ ≤ C) →
      Tendsto (fun k => ∫ X, ‖∫ x, f x ∂(TauCeti.Probability.empiricalFiniteMeasure
        (isHermitian_conjTranspose_mul_self (matrixProduct (n k) L X)).eigenvalues : Measure ℝ)
        - ∫ x, f x ∂ρ‖ ∂Γ[n k, L]) atTop (𝓝 0)) :
    ∃ R, ρ (Set.Ioi R) = 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_tendsto_measureReal_opNorm_matrixProduct n L hc hn0 hratio
  set f : ℝ → ℝ := fun x => min (max (x - C ^ 2) 0) 1 with hf
  have hfc : Continuous f := by fun_prop
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_min (le_max_right _ _) zero_le_one
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (hf0 x)]; exact min_le_right _ _
  set a := ∫ x, f x ∂ρ with ha
  -- on the event `‖Y‖ ≤ C`, the empirical integral of `f` vanishes
  have hgood : ∀ k X, ‖matrixProduct (n k) L X‖ ≤ C → ∫ x, f x
      ∂(TauCeti.Probability.empiricalFiniteMeasure
        (isHermitian_conjTranspose_mul_self (matrixProduct (n k) L X)).eigenvalues
          : Measure ℝ) = 0 := fun k X hX => by
    have hH := isHermitian_conjTranspose_mul_self (matrixProduct (n k) L X)
    have hle : ∀ i, hH.eigenvalues i ≤ C ^ 2 := fun i => by
      refine (Real.le_norm_self _).trans ((norm_le_pi_norm hH.eigenvalues i).trans ?_)
      rw [← Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hH,
        l2_opNorm_conjTranspose_mul_self, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hX 2
    rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
      Finset.sum_eq_zero fun i _ => ?_, smul_zero]
    simp only [hf, max_eq_right (sub_nonpos.2 (hle i)), min_eq_left zero_le_one]
  have hbound : ∀ k, |a| * (1 - (Γ[n k, L]).real {X | C < ‖matrixProduct (n k) L X‖})
      ≤ ∫ X, ‖∫ x, f x ∂(TauCeti.Probability.empiricalFiniteMeasure
        (isHermitian_conjTranspose_mul_self (matrixProduct (n k) L X)).eigenvalues : Measure ℝ)
        - a‖ ∂Γ[n k, L] := fun k => by
    have hB : MeasurableSet {X | C < ‖matrixProduct (n k) L X‖} :=
      (isOpen_lt continuous_const (continuous_matrixProduct (n k) L).norm).measurableSet
    rw [← probReal_compl_eq_one_sub hB, mul_comm, ← smul_eq_mul,
      ← integral_indicator_const _ hB.compl]
    refine integral_mono ((integrable_const _).indicator hB.compl)
      (integrable_norm_integral_empirical_sub n L k hfc hf1 a) fun X => ?_
    by_cases hX : C < ‖matrixProduct (n k) L X‖
    · rw [Set.indicator_of_notMem (by simpa using hX)]
      exact norm_nonneg _
    · rw [Set.indicator_of_mem (by simpa using not_lt.1 hX), hgood k X (not_lt.1 hX), zero_sub,
        norm_neg, Real.norm_eq_abs]
  have hlow : Tendsto (fun k => |a| * (1 - (Γ[n k, L]).real
      {X | C < ‖matrixProduct (n k) L X‖})) atTop (𝓝 |a|) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hC).const_mul |a|
    rwa [sub_zero, mul_one] at this
  have ha0 : a = 0 := abs_nonpos_iff.1 (le_of_tendsto_of_tendsto' hlow (hlim f hfc 1 hf1) hbound)
  -- `f` is positive exactly above `C ^ 2`
  have hfi : Integrable f ρ := .of_bound hfc.aestronglyMeasurable 1 (.of_forall hf1)
  have h := (integral_eq_zero_iff_of_nonneg hf0 hfi).1 ha0
  refine ⟨C ^ 2, measure_mono_null (fun x (hx : C ^ 2 < x) => ?_) (ae_iff.1 h)⟩
  exact (lt_min (lt_max_of_lt_left (sub_pos.2 hx)) one_pos).ne'

/-- **The limiting eigenvalue distribution of a product of Gaussian matrices**, thesis (3.4) and
(3.5). There is a probability measure `ρ` on `[0, ∞)` with Stieltjes transform `(1 - m) / λ` at
`-λ`, and the eigenvalue distribution of `Yᵀ Y` converges to it weakly, in mean. -/
theorem exists_measure_tendsto_eigenvalues_gaussianProduct (n : ℕ → ℕ → ℕ) (L : ℕ)
    {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hpos : ∀ k, 0 < n k 0) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, 0 ≤ x)
      ∧ (∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
          lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
          ∫ x, (x + lam)⁻¹ ∂ρ = (1 - m) / lam)
      ∧ ∀ f : ℝ → ℝ, Continuous f → ∀ C : ℝ, (∀ x, ‖f x‖ ≤ C) →
        Tendsto (fun k => ∫ X, ‖∫ x, f x ∂(TauCeti.Probability.empiricalFiniteMeasure
          (isHermitian_conjTranspose_mul_self (matrixProduct (n k) L X)).eigenvalues : Measure ℝ)
          - ∫ x, f x ∂ρ‖ ∂Γ[n k, L]) atTop (𝓝 0) := by
  have hK : ∀ k X, ((matrixProduct (n k) L X)ᴴ * matrixProduct (n k) L X).IsHermitian :=
    fun k X => isHermitian_conjTranspose_mul_self _
  have hne : ∀ k, Nonempty (Fin (n k 0)) := fun k => Fin.pos_iff_nonempty.1 (hpos k)
  have hps : ∀ k X, ((matrixProduct (n k) L X)ᴴ * matrixProduct (n k) L X).PosSemidef :=
    fun k X => posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  set μ := fun k X => (TauCeti.Probability.empiricalFiniteMeasure (hK k X).eigenvalues
    : Measure ℝ) with hμ
  have hμm : ∀ k, Measurable (μ k) := fun k => by
    refine measurable_coe_empiricalFiniteMeasure.comp
      (Measurable.of_eval <| Matrix.IsHermitian.measurable_eigenvalues (hK k) fun i j => ?_)
    have h := continuous_matrixProduct (n k) L
    exact ((h.matrix_transpose.matrix_mul h).matrix_elem i j).measurable
  have hsupp : ∀ k X, ∀ᵐ x ∂μ k X, 0 ≤ x := fun k X =>
    ae_nonneg_empirical (hps k X).eigenvalues_nonneg
  have hex (lam : ℝ) : ∃ m : ℝ, 0 < lam → 0 ≤ m ∧ (∀ ℓ < L, c ℓ * m < 1) ∧
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) := by
    by_cases h : 0 < lam
    · obtain ⟨m, hm, -⟩ := existsUnique_productEquation L (fun ℓ hℓ => (hc ℓ hℓ).le) h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hex
  have hconv : ∀ lam : ℝ, 0 < lam → Tendsto (fun k => ∫ X, ‖∫ x, (x + lam)⁻¹ ∂μ k X
      - (1 - m lam) / lam‖ ∂Γ[n k, L]) atTop (𝓝 0) := fun lam hlam => by
    obtain ⟨h0, h1, h2⟩ := hm lam hlam
    have h := (tendsto_integral_abs_trace_resolvent_sub_gaussianProduct n L hc hn0 hratio hlam h0
      h1 h2).div_const lam
    rw [zero_div] at h
    refine h.congr fun k => ?_
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun X => ?_)
    have e : ∫ x, (x + lam)⁻¹ ∂μ k X = (1 - ((matrixProduct (n k) L X)ᵀ * matrixProduct (n k) L X
        * ((matrixProduct (n k) L X)ᵀ * matrixProduct (n k) L X + lam • 1)⁻¹).trace / n k 0)
          / lam := by
      have := integral_inv_add_empirical (hps k X) hlam
      rwa [Fintype.card_fin] at this
    dsimp only
    rw [e, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hlam]
    congr 1
    rw [abs_sub_comm]
    congr 1
    ring
  have htight := tendsto_mul_one_sub_productEquation L hc (fun lam hlam => (hm lam hlam))
  obtain ⟨ρ, hρ, hρ0, hρg⟩ := exists_measure_of_tendsto_integral_inv_add hμm hsupp
    (g := fun lam => (1 - m lam) / lam) hconv htight
  refine ⟨ρ, hρ, hρ0, fun lam m' hlam h0 h1 h2 => ?_, fun f hf C hC => ?_⟩
  · have hu := (existsUnique_productEquation L (fun ℓ hℓ => (hc ℓ hℓ).le) hlam).unique
      (hm lam hlam) ⟨h0, h1, h2⟩
    rw [hρg lam hlam, hu]
  exact tendsto_integral_norm_integral_sub_of_inv_add hμm hρ0 hsupp
    (fun lam hlam => by simpa only [hρg lam hlam] using hconv lam hlam) hf hC

end ProbabilityTheory

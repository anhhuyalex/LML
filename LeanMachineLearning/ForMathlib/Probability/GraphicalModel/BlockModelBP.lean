/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpProductApproximation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DensityPerturbation
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.NormalizedProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import TauCeti.LinearAlgebra.Matrix.Centering

/-!
# Belief propagation for the stochastic block model

Krzakala–Zdeborová, Sections 10.3 and 10.4. Labels live in a finite type `Λ`, `c : Λ → Λ → ℝ` is
the affinity matrix, `n : Λ → ℝ` the group fractions, and the update of a message with weights `w`
(the fractions times the field factor `exp (-h)`) and incoming messages `χ` indexed by `T` is
proportional to `w a * ∏ k ∈ T, ∑ b, c a b * χ k b` (10.15).

The graph is *balanced* when every label has the same average degree, `∑ b, c a b * n b = d`
(10.29). Then constant messages equal to `n` are a fixed point (10.30), the derivative of the
update there is `n a * (c a b / d - 1)` (10.33), and the Bethe free entropy is
`-(d / 2) * (1 - log d)` (10.31). For two affinities, equal group sizes and degree `d`, the
stability criterion `d * λ² > 1` reads `|c_in - c_out| > q * √d` (10.37).

The Potts model of Section 6 is the case `c a b = 1 - θ * [a = b]` with `n = 1 / q`, so the
Jacobian below is also (6.19).

## Main results

* `BlockModel.sum_abs_normalizeWeights_nonedge_sub_le`: the error of replacing non-edge products
  by an external field, as in (10.14)–(10.16).
* `BlockModel.bpUpdate_const`: the paramagnetic fixed point (10.30).
* `BlockModel.hasDerivAt_bpUpdate_const`: the transfer matrix (10.33).
* `BlockModel.transferMatrix_eq_smul_centeringMatrix`: its eigenvalues for two affinities (10.37).
* `BlockModel.one_lt_mul_sq_iff`: the Kesten–Stigum condition (10.36)–(10.37).
* `BlockModel.paramagnet_betheFreeEntropy`: the paramagnetic free entropy (10.31).
-/

@[expose] public section

open Finset Real TauCeti

namespace BlockModel

variable {Λ κ : Type*} [Fintype Λ]

open MeasureTheory in
/-- The normalized update changes by at most `2 ε exp H` in the sum of absolute differences
when the non-edge product is replaced by an exponential field. The error budget `ε` accounts
for quadratic Taylor errors, changes in incoming messages and the terms included only in the
field. The common weight `w` contains the prior and all unchanged factors. -/
theorem sum_abs_normalizeWeights_nonedge_sub_le {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) {w : Λ → ℝ} (hw : ∀ a, 0 ≤ w a) (hwpos : 0 < ∑ a, w a)
    {p q : Λ → ι → ℝ} (hp : ∀ a i, i ∈ s → p a i ∈ Set.Ico 0 1)
    (hq : ∀ a i, i ∈ t → 0 ≤ q a i) {ε H : ℝ}
    (herror : ∀ a, (∑ i ∈ s, (p a i) ^ 2 / 2) + (∑ i ∈ s, |p a i - q a i|) +
      ∑ i ∈ t \ s, q a i ≤ ε)
    (hH : ∀ a, ∑ i ∈ t, q a i ≤ H) :
    ∑ a, |normalizeWeights (fun b => w b * ∏ i ∈ s, (1 - p b i)) a -
      normalizeWeights (fun b => w b * exp (-(∑ i ∈ t, q b i))) a| ≤ 2 * (ε * exp H) := by
  classical
  let : MeasurableSpace Λ := ⊤
  let : DiscreteMeasurableSpace Λ := ⟨fun _ => trivial⟩
  let Z : Λ → ℝ := fun a => w a * ∏ i ∈ s, (1 - p a i)
  let Z' : Λ → ℝ := fun a => w a * exp (-(∑ i ∈ t, q a i))
  have hP (a : Λ) : 0 < ∏ i ∈ s, (1 - p a i) :=
    prod_pos fun i hi => sub_pos.2 (hp a i hi).2
  have hZ0 (a : Λ) : 0 ≤ Z a := mul_nonneg (hw a) (hP a).le
  obtain ⟨a, ha, hwa⟩ := (Finset.sum_pos_iff_of_nonneg (fun b _ => hw b)).mp hwpos
  have hε : 0 ≤ ε :=
    (add_nonneg (by positivity) (sum_nonneg fun i hi => hq a i (mem_sdiff.mp hi).1)).trans
      (herror a)
  have hZpos : 0 < ∫ b, Z b ∂Measure.count := by
    rw [integral_count]
    exact sum_pos' (fun b _ => hZ0 b) ⟨a, ha, mul_pos hwa (hP a)⟩
  have hZ'pos : 0 < ∫ b, Z' b ∂Measure.count := by
    rw [integral_count]
    exact sum_pos' (fun b _ => mul_nonneg (hw b) (exp_pos _).le)
      ⟨a, ha, mul_pos hwa (exp_pos _)⟩
  have hrel (b : Λ) : |Z b - Z' b| ≤ ε * exp H * Z' b := by
    have herr := (abs_prod_one_sub_sub_exp_neg_sum_le_of_subset hst
      (fun i hi => ⟨(hp b i hi).1, (hp b i hi).2.le⟩) (hq b)).trans (herror b)
    have hfield : 1 ≤ exp (H - ∑ i ∈ t, q b i) := one_le_exp_iff.2 (sub_nonneg.2 (hH b))
    calc
      |Z b - Z' b| ≤ w b * ε := by
        dsimp only [Z, Z']
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw b)]
        exact mul_le_mul_of_nonneg_left herr (hw b)
      _ ≤ (w b * ε) * exp (H - ∑ i ∈ t, q b i) := by
        exact le_mul_of_one_le_right (mul_nonneg (hw b) hε) hfield
      _ = ε * exp H * Z' b := by rw [exp_sub, div_eq_mul_inv, ← exp_neg]; dsimp [Z']; ring
  have h := integral_abs_div_integral_sub_div_integral_le
    (μ := Measure.count) Integrable.of_finite Integrable.of_finite hZ0 hZpos hZ'pos hrel
  simpa only [normalizeWeights_apply, integral_count, Z, Z'] using h

/-- **The paramagnetic fixed point** (10.30). When each label has the same weighted row sum
`d` (10.29), a label-independent field and constant incoming messages `n` give back `n`
provided the common factor is nonzero. -/
theorem bpUpdate_const {𝕜 : Type*} [Semifield 𝕜] {n : Λ → 𝕜} {c : Λ → Λ → 𝕜} {d e : 𝕜}
    (hn : ∑ a, n a = 1) (hc : ∀ a, ∑ b, c a b * n b = d) (T : Finset κ)
    (hscale : e * d ^ T.card ≠ 0) :
    normalizeWeights (fun a => n a * e * ∏ _k ∈ T, ∑ b, c a b * n b) = n := by
  have hweight (a : Λ) : n a * e * d ^ T.card = (e * d ^ T.card) * n a := by ac_rfl
  simp only [hc, prod_const, hweight, normalizeWeights_const_mul hscale]
  funext a
  simp [hn]

/-- **The transfer matrix** (10.33). In a balanced graph, the derivative of the update at
the paramagnetic fixed point in entry `b` of incoming message `k₀` is `n a * (c a b / d - 1)`.
Only column `b` needs the corresponding weighted column sum, which follows from symmetry. -/
theorem hasDerivAt_bpUpdate_const [DecidableEq Λ] [DecidableEq κ] {n : Λ → ℝ} {c : Λ → Λ → ℝ}
    {d e : ℝ} (hn : ∑ a, n a = 1) (hc : ∀ a, ∑ b, c a b * n b = d)
    (hd : d ≠ 0) (he : e ≠ 0) {T : Finset κ} {k₀ : κ} (hk₀ : k₀ ∈ T) (a b : Λ)
    (hcol : ∑ i, n i * c i b = d) :
    HasDerivAt (fun y => normalizeWeights (fun i => n i * e * ∏ k ∈ T,
      ∑ j, c i j * (n j + if k = k₀ ∧ j = b then y else 0)) a) (n a * (c a b / d - 1)) 0 := by
  have hfactor (i : Λ) (k : κ) (y : ℝ) :
      ∑ j, c i j * (n j + if k = k₀ ∧ j = b then y else 0) =
        d + if k = k₀ then c i b * y else 0 := by
    by_cases hk : k = k₀ <;> simp [hk, mul_add, sum_add_distrib, hc, mul_ite]
  simp only [hfactor]
  have h := hasDerivAt_normalizeWeights_mul_prod_ite hk₀ hn (fun _ => d) (fun _ _ => hd)
    he (fun i => c i b) a
  rw [hcol, mul_div_assoc, sub_div, div_self hd] at h
  exact h

/-- The equal-size two-affinity transfer matrix in (10.37) is a scalar multiple of the
centering matrix. Its action on a vector follows from `Matrix.centeringMatrix_mulVec_apply`. -/
theorem transferMatrix_eq_smul_centeringMatrix [DecidableEq Λ] {cin cout d : ℝ} (hd : d ≠ 0)
    (hbal : (Fintype.card Λ : ℝ) * d = cin + (Fintype.card Λ - 1) * cout) :
    Matrix.of (fun a b : Λ =>
      (Fintype.card Λ : ℝ)⁻¹ * ((if a = b then cin else cout) / d - 1)) =
      ((cin - cout) / (Fintype.card Λ * d)) • Matrix.centeringMatrix Λ := by
  ext a b
  have hq : (Fintype.card Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨a⟩).ne'
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.centeringMatrix_apply]
  split_ifs <;> field_simp <;> linear_combination -hbal

/-- **The Kesten–Stigum condition** (10.36)–(10.37): with average degree `d` and second eigenvalue
`(c_in - c_out) / (q * d)`, the paramagnet is unstable exactly when `|c_in - c_out| > q * √d`. -/
theorem one_lt_mul_sq_iff {q d x : ℝ} (hq : 0 < q) (hd : 0 < d) :
    1 < d * (x / (q * d)) ^ 2 ↔ q * √d < |x| := by
  have h : d * (x / (q * d)) ^ 2 = x ^ 2 / (q * √d) ^ 2 := by
    rw [mul_pow, sq_sqrt hd.le]
    field_simp
  rw [h, one_lt_div (by positivity), sq_lt_sq, abs_of_pos (mul_pos hq (sqrt_pos.2 hd))]

/-- **The paramagnetic Bethe free entropy** (10.31). On a graph with `N` vertices and average
degree `d`, the site terms (10.22) at constant messages are `exp (-d) * d ^ deg` and the edge
terms (10.20) are `d`, so (10.23) equals `-(d / 2) * (1 - log d)`. -/
theorem paramagnet_betheFreeEntropy {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ} (hd : 0 < d)
    (hdeg : (2 * G.edgeFinset.card : ℝ) = d * Fintype.card V) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i, log (exp (-d) * d ^ G.degree i) -
        (Fintype.card V : ℝ)⁻¹ * ∑ _e ∈ G.edgeFinset, log d + d / 2 =
      -(d / 2) * (1 - log d) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : ∑ i, (G.degree i : ℝ) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h : ∀ i, log (exp (-d) * d ^ G.degree i) = -d + G.degree i * log d := fun i => by
    rw [log_mul (exp_pos _).ne' (pow_pos hd _).ne', log_exp, log_pow]
  simp only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, hsum]
  have hM : (G.edgeFinset.card : ℝ) = d * Fintype.card V / 2 := by linarith
  rw [hM]
  field_simp
  ring

end BlockModel

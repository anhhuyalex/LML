/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import LeanMachineLearning.ForMathlib.Statistics.LassoStability
public import TauCeti.Statistics.HighDimensional.SparseRecovery.SubgaussianDesign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Restricted isometry of Gaussian matrices in the proportional regime

Let the `n × d` matrix `A` have i.i.d. centred Gaussian entries of variance `1 / n` and let
`d / n → α`. Then with probability tending to `1`, `A` has the restricted isometry property of
order `ρ n` and constant `δ`, provided `C ρ log (e α / ρ) < δ²` for a universal constant `C`.
This reads Tau Ceti's `rip_of_subgaussian` in the proportional regime, for arbitrary index types.

## Main results

* `ProbabilityTheory.exists_measureReal_not_hasRIP_gaussian`: the non-asymptotic bound.
* `ProbabilityTheory.exists_tendsto_measureReal_not_hasRIP_gaussian`.

## References

* S. Foucart and H. Rauhut, *A mathematical introduction to compressive sensing*, 2013,
  Theorem 9.2, through Tau Ceti.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Real Matrix
open scoped NNReal

namespace ProbabilityTheory

/-- `s log (e p / s)` increases with the sparsity `s ≤ p`. -/
private theorem mul_log_exp_div_le {x y p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y)
    (hyp : y ≤ p) : x * log (exp 1 * p / x) ≤ y * log (exp 1 * p / y) := by
  have hp : 0 < p := hy.trans_le hyp
  have h1 : 1 ≤ log (exp 1 * p / y) := by
    rw [mul_div_assoc, log_mul (exp_pos 1).ne' (div_pos hp hy).ne', log_exp]
    linarith [log_nonneg ((one_le_div hy).2 hyp)]
  rcases hx.eq_or_lt with rfl | hx0
  · rw [zero_mul]
    exact mul_nonneg hy.le (zero_le_one.trans h1)
  have h2 : log (exp 1 * p / x) = log (exp 1 * p / y) + log (y / x) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h3 : x * log (y / x) ≤ y - x := by
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx0)) hx).trans_eq ?_
    field_simp
  rw [h2, mul_add]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hxy)]

/-- The restricted isometry property of `X / √n` is a closed condition on the entries. -/
private theorem isClosed_setOf_hasRIP (n p s : ℕ) (δ : ℝ) :
    IsClosed {ω : Fin n × Fin p → ℝ |
      ((√(n : ℝ))⁻¹ • Matrix.of fun i j => ω (i, j)).HasRIP s δ} := by
  simp only [Matrix.hasRIP_def, Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
  have h : Continuous fun ω : Fin n × Fin p → ℝ =>
      ‖((√(n : ℝ))⁻¹ • Matrix.of fun i j => ω (i, j)).toEuclideanLin x‖ ^ 2 := by
    refine (Continuous.norm ?_).pow 2
    simp only [Matrix.toLpLin_apply]
    refine (PiLp.continuous_toLp 2 _).comp ?_
    have hM : Continuous fun ω : Fin n × Fin p → ℝ => Matrix.of fun i j => ω (i, j) :=
      continuous_matrix fun i j => continuous_apply (i, j)
    exact (hM.const_smul ((√(n : ℝ))⁻¹)).matrix_mulVec continuous_const
  exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)

universe u v in
/-- **Restricted isometry of a Gaussian matrix**: if `A` has i.i.d. `N(0, 1 / n)` entries, `n`
rows and `p` columns and `C / δ² · s log (e p / s) ≤ n`, then `A` fails to have the restricted
isometry property of order `s` with constant `δ` with probability at most `2 exp (-c δ² n)`.
This is Tau Ceti's `rip_of_subgaussian` (Foucart and Rauhut, Theorem 9.2) for the standard
Gaussian matrix, with arbitrary finite index types. -/
theorem exists_measureReal_not_hasRIP_gaussian :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
      [DecidableEq κ] (s : ℕ) (δ : ℝ), 0 < δ → δ < 1 → s ≤ Fintype.card κ →
      C / δ ^ 2 * s * log (exp 1 * Fintype.card κ / s) ≤ Fintype.card ι →
      (stdGaussian (EuclideanSpace ℝ (ι × κ))).real
        {ξ | ¬(Matrix.of fun i j => ξ (i, j) / √(Fintype.card ι)).HasRIP s δ} ≤
          2 * exp (-c * δ ^ 2 * Fintype.card ι) := by
  obtain ⟨C, c, hC, hc, h⟩ := TauCeti.rip_of_subgaussian 1
  refine ⟨C, c, hC, hc, fun {ι κ} _ _ _ s δ hδ hδ1 hsp hsize => ?_⟩
  set n := Fintype.card ι
  set p := Fintype.card κ
  set μ := Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1 with hμ
  have h1 := h μ n p s (fun ω => Matrix.of fun i j => ω (i, j)) δ
    (iIndepFun_pi fun _ => aemeasurable_id)
    (fun i j => by simpa using hasSubgaussianMGF_eval_pi_gaussianReal (i, j) 1)
    (fun i j => by
      have h2 := (measurePreserving_eval (fun _ : Fin n × Fin p => gaussianReal 0 1)
        (i, j)).hasLaw
      have h3 := h2.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
      simp only [Function.comp_def, Function.eval] at h3
      simp only [Matrix.of_apply]
      rw [h3]
      have h4 := variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id
        (integral_id_gaussianReal (μ := 0) (v := 1))
      rw [variance_id_gaussianReal, NNReal.coe_one] at h4
      exact h4.symm)
    hδ hδ1 hsp hsize
  have h2 : μ.real {ω | ¬((√(n : ℝ))⁻¹ • Matrix.of fun i j => ω (i, j)).HasRIP s δ} ≤
      2 * exp (-c * δ ^ 2 * n) := by
    have hm := (isClosed_setOf_hasRIP n p s δ).measurableSet
    change μ.real {ω | ((√(n : ℝ))⁻¹ • Matrix.of fun i j => ω (i, j)).HasRIP s δ}ᶜ ≤ _
    rw [probReal_compl_eq_one_sub hm]
    linarith
  -- transport to the matrix indexed by `Fin`
  set e := Fintype.equivFin ι
  set f := Fintype.equivFin κ
  set T := fun ξ : EuclideanSpace ℝ (ι × κ) => fun q : Fin n × Fin p =>
    ξ (e.symm q.1, f.symm q.2) with hT
  have hlaw : (stdGaussian (EuclideanSpace ℝ (ι × κ))).map T = μ := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    refine (congrArg (Measure.map · _) ?_).trans
      (measurePreserving_piCongrLeft (fun _ : Fin n × Fin p => gaussianReal 0 1)
        (e.prodCongr f)).map_eq
    funext ω q
    have h := MeasurableEquiv.piCongrLeft_apply_apply (e := e.prodCongr f)
      (β := fun _ : Fin n × Fin p => ℝ) ω (e.symm q.1, f.symm q.2)
    rw [show (e.prodCongr f) (e.symm q.1, f.symm q.2) = q by simp] at h
    exact h.symm
  refine le_trans ?_ h2
  rw [← hlaw]
  refine ENNReal.toReal_mono (measure_ne_top _ _)
    (le_trans (measure_mono fun ξ hξ => ?_) (Measure.le_map_apply (by fun_prop) _))
  refine fun hR => hξ ?_
  have h4 := hR.submatrix_equiv e f
  convert h4 using 1
  ext i j
  simp [hT, div_eq_inv_mul]

/-- **Restricted isometry of Gaussian matrices in the proportional regime**: there is a universal
`C` such that if `d / n → α`, `0 < ρ < α` and `C ρ log (e α / ρ) < δ²`, then a matrix with
i.i.d. `N(0, 1 / n)` entries has the restricted isometry property of order `⌊ρ n⌋` with constant
`δ` with probability tending to `1`. -/
theorem exists_tendsto_measureReal_not_hasRIP_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
      [∀ N, DecidableEq (κ N)] {α ρ δ : ℝ},
      Tendsto (fun N => Fintype.card (ι N)) atTop atTop →
      Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α) →
      0 < ρ → ρ < α → 0 < δ → δ < 1 → C * ρ * log (exp 1 * α / ρ) < δ ^ 2 →
      Tendsto (fun N => (stdGaussian (EuclideanSpace ℝ (ι N × κ N))).real
        {ξ | ¬(Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))).HasRIP
          ⌊ρ * Fintype.card (ι N)⌋₊ δ}) atTop (𝓝 0) := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_measureReal_not_hasRIP_gaussian
  refine ⟨C, hC, fun {ι κ} _ _ _ {α ρ δ} hn hmn hρ hρα hδ hδ1 hsmall => ?_⟩
  have hα : 0 < α := hρ.trans hρα
  have hnR : Tendsto (fun N => (Fintype.card (ι N) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hexp : Tendsto (fun N => 2 * exp (-c * δ ^ 2 * Fintype.card (ι N))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => c * δ ^ 2 * Fintype.card (ι N)) atTop atTop :=
      hnR.const_mul_atTop (by positivity)
    have h2 := (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
    rw [mul_zero] at h2
    exact h2.congr fun N => by rw [Function.comp_apply]; ring_nf
  have hlog : Tendsto (fun N => C * ρ * log (exp 1 *
      ((Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) / ρ)) atTop
      (𝓝 (C * ρ * log (exp 1 * α / ρ))) :=
    (((hmn.const_mul (exp 1)).div_const ρ).log (by positivity)).const_mul (C * ρ)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hexp
  filter_upwards [hn.eventually_gt_atTop 0, hmn.eventually (eventually_ge_nhds hρα),
    hlog.eventually (eventually_le_nhds hsmall)] with N h0 hρd hlogN
  set n := Fintype.card (ι N) with hndef
  set p := Fintype.card (κ N) with hpdef
  set s := ⌊ρ * n⌋₊ with hsdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
  have hρp : ρ * n ≤ p := (le_div_iff₀ hn0).1 hρd
  have hsρ : (s : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
  have hsp : s ≤ p := by exact_mod_cast hsρ.trans hρp
  have hsize : C / δ ^ 2 * s * log (exp 1 * p / s) ≤ n := by
    have h1 := mul_log_exp_div_le (p := (p : ℝ)) (Nat.cast_nonneg s) hsρ (mul_pos hρ hn0) hρp
    have h2 : exp 1 * p / (ρ * n) = exp 1 * ((p : ℝ) / n) / ρ := by field_simp
    rw [h2] at h1
    rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hδ 2)]
    refine (mul_le_mul_of_nonneg_left h1 hC.le).trans ?_
    have h3 := mul_le_mul_of_nonneg_right hlogN hn0.le
    linarith
  exact h s δ hδ hδ1 hsp hsize

end ProbabilityTheory

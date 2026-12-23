/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedSteinCoord

/-!
# Interpolation along `√v` for confined extended replica Gibbs states

Given a field `S_v(w, (x, ξ)) = √v (X x ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + c_ξ ξ)` and a nonpositive
potential `u ≤ 0`, this file differentiates the `R`-replica expectations of unbounded observables
of polynomial growth along `v ∈ (0, 1)`, using the Stein formula of
`Gibbs/ReplicaConfinedSteinCoord`. The confinement setting is described in
`Gibbs/ReplicaConfinedGaussianProduct`.

## Main statements

* `MeasureTheory.hasDerivAt_integral_pi_tilted_prod_gaussianReal_sqrt`: the derivative in `v` of
  the `w`-averaged `R`-replica expectation.
* `MeasureTheory.hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt`: differentiation
  in `v ∈ (0, 1)` and Gaussian integration by parts of the disorder-averaged `R`-replica
  expectation along `S_v`, producing the continuous-spin four-group covariance formula (the
  model-free core of Talagrand's Lemma 3.2.8 and of the second-order cavity step in Theorem 3.2.14).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology BigOperators

namespace MeasureTheory

section ConfinedExtended

variable {E K R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
/-- Pointwise in `w`, the derivative in `v ∈ (0, 1)` of an `R`-replica expectation along
`S_v(w, (x, ξ)) = √v (X x ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + c_ξ ξ)` under a confined base energy `E₀`. -/
private theorem hasDerivAt_pi_tilted_prod_gaussianReal_sqrt_w [Fintype K] [Fintype R]
    [DecidableEq R] {κ B₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    (w : K → ℝ) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    let S (v : ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let S' (v : ℝ) (p : E × ℝ) : ℝ :=
      (1 / (2 * Real.sqrt v)) * (X p.1 ⬝ᵥ w) - (1 / (2 * Real.sqrt (1 - v))) * (Y ⬝ᵥ w + c_ξ * p.2)
    let ν (v : ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S v p))
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    HasDerivAt
      (fun v => ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S v (σ r))
        ∂(Measure.pi fun _ : R => ν v))
      ((∑ i : R, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * S' v₀ (σ i) *
            (ψ_d i (S v₀ (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S v₀ (σ r)))
          ∂(Measure.pi fun _ : R => ν v₀)) -
        (Fintype.card R : ℝ) * ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * S' v₀ (σ none) *
            (∏ r, ψ r (S v₀ (σ (some r)))) * deriv u (S v₀ (σ none))
          ∂(Measure.pi fun _ : Option R => ν v₀))
      v₀ := by
  intro S S' ν ψ_d
  set δ : ℝ := min (v₀ / 2) ((1 - v₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hv₀.1) (half_pos (sub_pos.2 hv₀.2))
  set U_v : Set ℝ := Ioo (v₀ - δ) (v₀ + δ)
  have hUv_nhds : U_v ∈ 𝓝 v₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hδ_le : ∀ v ∈ U_v, δ ≤ v ∧ δ ≤ 1 - v := fun v hv =>
    ⟨by linarith [hv.1, min_le_left (v₀ / 2) ((1 - v₀) / 2)],
     by linarith [hv.2, min_le_right (v₀ / 2) ((1 - v₀) / 2)]⟩
  have hν_eq : ∀ v, ν v = (μ.prod (volume : Measure ℝ)).tilted
      (fun p => E₀ p.1 + u (S v p) - p.2 ^ 2 / 2) :=
    fun v => tilted_prod_gaussianReal_zero_one μ _
  have hum : Measurable u := hu.continuous.measurable
  have hdu : Measurable (deriv u) := measurable_deriv u
  have hSm : ∀ v, Measurable (S v) := fun v => by
    have hdot : Measurable fun p : E × ℝ => X p.1 ⬝ᵥ w :=
      Finset.measurable_sum _ fun k _ => ((hXm k).comp measurable_fst).mul_const (w k)
    exact (hdot.const_mul _).add ((measurable_const.add (measurable_snd.const_mul c_ξ)).const_mul _)
  have hS'm : ∀ v, Measurable (S' v) := fun v => by
    have hdot : Measurable fun p : E × ℝ => X p.1 ⬝ᵥ w :=
      Finset.measurable_sum _ fun k _ => ((hXm k).comp measurable_fst).mul_const (w k)
    exact (hdot.const_mul _).sub ((measurable_const.add (measurable_snd.const_mul c_ξ)).const_mul _)
  have hem : ∀ v, Measurable fun p : E × ℝ => E₀ p.1 + u (S v p) - p.2 ^ 2 / 2 := fun v =>
    ((hE₀m.comp measurable_fst).add (hum.comp (hSm v))).sub
      ((measurable_snd.pow_const 2).div_const 2)
  have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by positivity)
  have hconf : ∀ v p, E₀ p.1 + u (S v p) - p.2 ^ 2 / 2 ≤
      0 + B₀ * ‖p‖ - min κ (1 / 2) * ‖p‖ ^ 2 :=
    fun v => prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0 (S v)
  have hS_der : ∀ p : E × ℝ, ∀ v ∈ U_v, HasDerivAt (fun s => S s p) (S' v p) v := fun p v hv => by
    obtain ⟨hv1, hv2⟩ := hδ_le v hv
    have h1 := (Real.hasDerivAt_sqrt (hδ.trans_le hv1).ne').mul_const (X p.1 ⬝ᵥ w)
    have h2 := ((Real.hasDerivAt_sqrt (hδ.trans_le hv2).ne').comp v
      ((hasDerivAt_id v).const_sub 1)).mul_const (Y ⬝ᵥ w + c_ξ * p.2)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [S', Function.comp_def]
    ring
  have hed : ∀ p : E × ℝ, ∀ v ∈ U_v,
      HasDerivAt (fun s => E₀ p.1 + u (S s p) - p.2 ^ 2 / 2)
        (S' v p * deriv u (S v p)) v := fun p v hv =>
    ((((hu _).hasDerivAt.comp v (hS_der p v hv)).const_add (E₀ p.1)).sub_const
      (p.2 ^ 2 / 2)).congr_deriv (mul_comm _ _)
  set L_S' : ℝ := (1 / (2 * Real.sqrt δ)) *
    (|L_X| * (∑ k, |w k|) + |Y ⬝ᵥ w| + |c_ξ|)
  have hLS'0 : 0 ≤ L_S' := by
    have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hS'b : ∀ v ∈ U_v, ∀ p : E × ℝ, |S' v p| ≤ L_S' * (1 + ‖p‖) ^ (n_X + 1) := fun v hv p =>
    abs_sqrt_path_deriv_le hXb Y w c_ξ hδ (hδ_le v hv).1 (hδ_le v hv).2 p
  have he'b : ∀ v ∈ U_v, ∀ p : E × ℝ,
      |S' v p * deriv u (S v p)| ≤ (L_S' * |D₁|) * (1 + ‖p‖) ^ (n_X + 1) := fun v hv p =>
    (abs_mul_le_mul_of_abs_le (hS'b v hv p) ((hD₁ _).trans (le_abs_self _))).trans_eq (by ring)
  set Φ : ℝ → (R → E × ℝ) → ℝ := fun v σ => f (fun r => (σ r).1) * ∏ r, ψ r (S v (σ r))
  set Ψ' : ℝ → (R → E × ℝ) → ℝ := fun v σ =>
    f (fun r => (σ r).1) * ∑ j : R, S' v (σ j) * deriv (ψ j) (S v (σ j)) *
      ∏ r ∈ Finset.univ.erase j, ψ r (S v (σ r))
  have hΦm : ∀ v, Measurable (Φ v) := fun v =>
    (hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r))).mul
      (Finset.measurable_prod _ fun r _ =>
        (hψd r).continuous.measurable.comp ((hSm v).comp (measurable_pi_apply r)))
  have hΨ'm : Measurable (Ψ' v₀) :=
    (hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r))).mul
      (Finset.measurable_sum _ fun j _ =>
        ((((hS'm v₀).comp (measurable_pi_apply j)).mul
          ((measurable_deriv (ψ j)).comp ((hSm v₀).comp (measurable_pi_apply j)))).mul
          (Finset.measurable_prod _ fun r _ =>
            (hψd r).continuous.measurable.comp ((hSm v₀).comp (measurable_pi_apply r)))))
  set C_ψ : ℝ := (1 + |M₀| + |M₁|) ^ Fintype.card R
  have hfb_p : ∀ σ : R → E × ℝ, |f (fun r => (σ r).1)| ≤ |C_f| * ∏ r, (1 + ‖σ r‖) ^ m_f :=
    abs_comp_le_prod_of_injective hfb norm_fst_le Function.injective_id
  have hΦb : ∀ v ∈ U_v, ∀ σ : R → E × ℝ,
      |Φ v σ| ≤ (|C_f| * C_ψ * (1 + L_S' * Fintype.card R)) *
        ∏ r, (1 + ‖σ r‖) ^ (m_f + (n_X + 1)) := fun v _ σ => by
    rw [abs_mul]
    have h1 : |∏ r, ψ r (S v (σ r))| ≤ C_ψ :=
      abs_prod_le_one_add_pow hM₀ M₁ _ fun r => S v (σ r)
    have h2 : ∏ r, (1 + ‖σ r‖) ^ m_f ≤ ∏ r, (1 + ‖σ r‖) ^ (m_f + (n_X + 1)) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r _ =>
        pow_le_pow_right₀ (by linarith [norm_nonneg (σ r)]) (Nat.le_add_right _ _)
    refine (mul_le_mul (hfb_p σ) h1 (abs_nonneg _) (by positivity)).trans ?_
    calc |C_f| * (∏ r, (1 + ‖σ r‖) ^ m_f) * C_ψ
        ≤ |C_f| * C_ψ * 1 * ∏ r, (1 + ‖σ r‖) ^ (m_f + (n_X + 1)) := by
          have := mul_le_mul_of_nonneg_left h2
            (mul_nonneg (abs_nonneg C_f) (by positivity : 0 ≤ C_ψ))
          linarith
      _ ≤ (|C_f| * C_ψ * (1 + L_S' * Fintype.card R)) *
            ∏ r, (1 + ‖σ r‖) ^ (m_f + (n_X + 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
            (Finset.prod_nonneg fun _ _ => by positivity)
  have hΨ'b : ∀ v ∈ U_v, ∀ σ : R → E × ℝ,
      |Ψ' v σ| ≤ (|C_f| * C_ψ * (1 + L_S' * Fintype.card R)) *
        ∏ r, (1 + ‖σ r‖) ^ (m_f + (n_X + 1)) := by
    intro v hv σ
    have hsum_le : |∑ j : R, S' v (σ j) * deriv (ψ j) (S v (σ j)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (S v (σ r))| ≤
        (C_ψ * (L_S' * Fintype.card R)) * ∏ r, (1 + ‖σ r‖) ^ (n_X + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : R, |S' v (σ j) * deriv (ψ j) (S v (σ j)) *
          ∏ r ∈ Finset.univ.erase j, ψ r (S v (σ r))| ≤
          (L_S' * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ (n_X + 1) := fun j => by
        rw [abs_mul, abs_mul]
        have hx : |S' v (σ j)| ≤ L_S' * ∏ r, (1 + ‖σ r‖) ^ (n_X + 1) :=
          (hS'b v hv (σ j)).trans (mul_le_mul_of_nonneg_left
            (one_add_norm_pow_le_prod σ (n_X + 1) j) hLS'0)
        have hpr : |deriv (ψ j) (S v (σ j))| *
            |∏ r ∈ Finset.univ.erase j, ψ r (S v (σ r))| ≤ C_ψ :=
          (abs_mul _ _).symm.trans_le
            (abs_deriv_mul_prod_erase_le hM₀ hM₁ j fun r => S v (σ r))
        calc |S' v (σ j)| * |deriv (ψ j) (S v (σ j))| *
              |∏ r ∈ Finset.univ.erase j, ψ r (S v (σ r))|
            = |S' v (σ j)| * (|deriv (ψ j) (S v (σ j))| *
                |∏ r ∈ Finset.univ.erase j, ψ r (S v (σ r))|) := by ring
          _ ≤ (L_S' * ∏ r, (1 + ‖σ r‖) ^ (n_X + 1)) * C_ψ :=
                mul_le_mul hx hpr (by positivity) (by positivity)
          _ = (L_S' * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ (n_X + 1) := by ring
      refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_of_eq (by ring)
    refine (abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) hsum_le).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
    have : 0 ≤ |C_f| * C_ψ := by positivity
    nlinarith
  have hΦd : ∀ σ : R → E × ℝ, ∀ v ∈ U_v, HasDerivAt (fun s => Φ s σ) (Ψ' v σ) v :=
    fun σ v hv => by
      have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
        (f := fun r s => ψ r (S s (σ r))) fun r _ =>
          ((hψd r _).hasDerivAt.comp v (hS_der (σ r) v hv))
      refine (hprod.const_mul (f (fun r => (σ r).1))).congr_deriv ?_
      dsimp only [Ψ', smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hmain := hasDerivAt_integral_pi_tilted_of_confining_replicaDiff
    (E := E × ℝ) (μ := μ.prod volume) (R := R) hκ' (s := U_v) hUv_nhds
    (e := fun v p => E₀ p.1 + u (S v p) - p.2 ^ 2 / 2)
    (e' := fun v p => S' v p * deriv u (S v p))
    (Ψ := Φ) (Ψ' := Ψ')
    (A := 0) (B := B₀) (L := L_S' * |D₁|) (n := n_X + 1)
    (C := |C_f| * C_ψ * (1 + L_S' * Fintype.card R)) (m := m_f + (n_X + 1))
    (fun v _ => hem v) ((hS'm v₀).mul (hdu.comp (hSm v₀)))
    (fun v _ => hconf v) he'b hed
    (fun v _ => hΦm v) hΨ'm hΦb hΨ'b hΦd
  simp_rw [hν_eq]
  refine hmain.congr_deriv ?_
  have hv₀_mem : v₀ ∈ U_v := ⟨by linarith, by linarith⟩
  have : IsProbabilityMeasure ((μ.prod volume).tilted
      (fun p => E₀ p.1 + u (S v₀ p) - p.2 ^ 2 / 2)) :=
    isProbabilityMeasure_tilted
      (integrable_exp_of_confining (μ := μ.prod volume) hκ' (hem v₀).aestronglyMeasurable
        (hconf v₀))
  have h1 : ∀ j : R, Integrable (fun σ : R → E × ℝ =>
      f (fun r => (σ r).1) * (S' v₀ (σ j) * deriv (ψ j) (S v₀ (σ j)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (S v₀ (σ r))))
      (Measure.pi fun _ : R => (μ.prod volume).tilted
        (fun p => E₀ p.1 + u (S v₀ p) - p.2 ^ 2 / 2)) := fun j => by
    refine integrable_pi_tilted_of_confining (μ := μ.prod volume) hκ'
      (hem v₀).aestronglyMeasurable (hconf v₀)
      ((hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r))).mul
        ((((hS'm v₀).comp (measurable_pi_apply j)).mul
          ((measurable_deriv (ψ j)).comp ((hSm v₀).comp (measurable_pi_apply j)))).mul
          (Finset.measurable_prod _ fun r _ =>
            (hψd r).continuous.measurable.comp
              ((hSm v₀).comp (measurable_pi_apply r))))).aestronglyMeasurable
      (C := |C_f| * (L_S' * C_ψ)) (m := m_f + (n_X + 1)) fun σ => ?_
    rw [Real.norm_eq_abs]
    have hx : |S' v₀ (σ j)| ≤ L_S' * ∏ r, (1 + ‖σ r‖) ^ (n_X + 1) :=
      (hS'b v₀ hv₀_mem (σ j)).trans (mul_le_mul_of_nonneg_left
        (one_add_norm_pow_le_prod σ (n_X + 1) j) hLS'0)
    have hpr : |deriv (ψ j) (S v₀ (σ j)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (S v₀ (σ r))| ≤ C_ψ :=
      abs_deriv_mul_prod_erase_le hM₀ hM₁ j fun r => S v₀ (σ r)
    have h2' : |S' v₀ (σ j) * deriv (ψ j) (S v₀ (σ j)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (S v₀ (σ r))| ≤
        (L_S' * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ (n_X + 1) := by
      rw [mul_assoc, abs_mul]
      exact (mul_le_mul hx hpr (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) h2'
  have h2 : ∀ j : R, Integrable (fun σ : R → E × ℝ =>
      (f (fun r => (σ r).1) * ∏ r, ψ r (S v₀ (σ r))) *
        (S' v₀ (σ j) * deriv u (S v₀ (σ j))))
      (Measure.pi fun _ : R => (μ.prod volume).tilted
        (fun p => E₀ p.1 + u (S v₀ p) - p.2 ^ 2 / 2)) := fun j => by
    refine integrable_pi_tilted_of_confining (μ := μ.prod volume) hκ'
      (hem v₀).aestronglyMeasurable (hconf v₀)
      (((hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r))).mul
        (Finset.measurable_prod _ fun r _ =>
          (hψd r).continuous.measurable.comp ((hSm v₀).comp (measurable_pi_apply r)))).mul
        (((hS'm v₀).comp (measurable_pi_apply j)).mul
          (hdu.comp ((hSm v₀).comp (measurable_pi_apply j))))).aestronglyMeasurable
      (C := (|C_f| * C_ψ) * (L_S' * |D₁|)) (m := m_f + (n_X + 1)) fun σ => ?_
    rw [Real.norm_eq_abs]
    have hp1 : |f (fun r => (σ r).1) * ∏ r, ψ r (S v₀ (σ r))| ≤
        (|C_f| * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ m_f := by
      rw [abs_mul]
      have hpr : |∏ r, ψ r (S v₀ (σ r))| ≤ C_ψ :=
        abs_prod_le_one_add_pow hM₀ M₁ _ fun r => S v₀ (σ r)
      exact (mul_le_mul (hfb_p σ) hpr (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hp2 : |S' v₀ (σ j) * deriv u (S v₀ (σ j))| ≤
        (L_S' * |D₁|) * ∏ r, (1 + ‖σ r‖) ^ (n_X + 1) :=
      (he'b v₀ hv₀_mem (σ j)).trans (mul_le_mul_of_nonneg_left
        (one_add_norm_pow_le_prod σ (n_X + 1) j) (by positivity))
    exact abs_mul_le_mul_prod_one_add_norm_pow hp1 hp2
  exact add_replicaDiff_prod_eq_sum_sub _ (fun σ => f (fun r => (σ r).1)) (S' v₀) (S v₀) u ψ h1 h2

/-- Differentiating in `v ∈ (0, 1)` under the shared standard Gaussian `w ~ γ_sh` for a confined
extended replica Gibbs state. -/
private theorem hasDerivAt_integral_w_pi_tilted_prod_gaussianReal_sqrt [Fintype K] [Fintype R]
    [DecidableEq R] {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) (hc₀ : 0 ≤ c₀)
    {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let S' (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      (1 / (2 * Real.sqrt v)) * (X p.1 ⬝ᵥ w) - (1 / (2 * Real.sqrt (1 - v))) * (Y ⬝ᵥ w + c_ξ * p.2)
    let ν (v : ℝ) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S v w p))
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    HasDerivAt
      (fun v => ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r))
        ∂(Measure.pi fun _ : R => ν v w) ∂γ_sh)
      ((∑ i : R, ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * S' v₀ w (σ i) *
            (ψ_d i (S v₀ w (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S v₀ w (σ r)))
          ∂(Measure.pi fun _ : R => ν v₀ w) ∂γ_sh) -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * S' v₀ w (σ none) *
            (∏ r, ψ r (S v₀ w (σ (some r)))) * deriv u (S v₀ w (σ none))
          ∂(Measure.pi fun _ : Option R => ν v₀ w) ∂γ_sh)
      v₀ := by
  intro γ_sh S S' ν ψ_d
  set δ : ℝ := min (v₀ / 2) ((1 - v₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hv₀.1) (half_pos (sub_pos.2 hv₀.2))
  set U_v : Set ℝ := Ioo (v₀ - δ) (v₀ + δ)
  have hUv_nhds : U_v ∈ 𝓝 v₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hv₀_mem : v₀ ∈ U_v := ⟨by linarith, by linarith⟩
  have hδ_le : ∀ v ∈ U_v, δ ≤ v ∧ δ ≤ 1 - v := fun v hv =>
    ⟨by linarith [hv.1, min_le_left (v₀ / 2) ((1 - v₀) / 2)],
     by linarith [hv.2, min_le_right (v₀ / 2) ((1 - v₀) / 2)]⟩
  have hv_Icc : ∀ v ∈ U_v, 0 ≤ v ∧ v ≤ 1 := fun v hv =>
    ⟨(hδ.trans_le (hδ_le v hv).1).le, by linarith [(hδ_le v hv).2, hδ]⟩
  set A_v : ℝ → E → K → ℝ := fun v x k => Real.sqrt v * X x k + Real.sqrt (1 - v) * Y k
  set c_v : ℝ → ℝ := fun v => Real.sqrt (1 - v) * c_ξ
  have hS_Av : ∀ v w p, S v w p = A_v v p.1 ⬝ᵥ w + c_v v * p.2 := fun v w p => by
    dsimp only [S, A_v, c_v, dotProduct]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have hAvm : ∀ v k, Measurable fun x => A_v v x k := fun v k =>
    ((hXm k).const_mul _).add measurable_const
  set s_Y : ℝ := ∑ k : K, |Y k|
  set s_A : ℝ := |L_X| * 2 ^ n_X + s_Y
  have hs_A : 0 ≤ s_A := by positivity
  have hAv_low : ∀ v ∈ U_v, ∀ k x, ‖x‖ ≤ 1 → |A_v v x k| ≤ s_A := fun v hv k x hx => by
    obtain ⟨hv0_le, hv1_le⟩ := hv_Icc v hv
    have hs1 : Real.sqrt v ≤ 1 := Real.sqrt_le_one.2 hv1_le
    have hs2 : Real.sqrt (1 - v) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have hX1 : |X x k| ≤ |L_X| * 2 ^ n_X :=
      (hXb k x).trans (mul_le_mul (le_abs_self _)
        (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) _)
        (by positivity) (abs_nonneg _))
    have hY1 : |Y k| ≤ s_Y :=
      Finset.single_le_sum (f := fun j => |Y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    dsimp only [A_v]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt v * |X x k| + Real.sqrt (1 - v) * |Y k|
        ≤ 1 * (|L_X| * 2 ^ n_X) + 1 * s_Y :=
          add_le_add (mul_le_mul hs1 hX1 (abs_nonneg _) zero_le_one)
            (mul_le_mul hs2 hY1 (abs_nonneg _) zero_le_one)
      _ = s_A := by dsimp only [s_A]; ring
  set C_ψ : ℝ := (1 + |M₀| + |M₁|) ^ Fintype.card R
  have hfb_p : ∀ σ : R → E × ℝ, |f (fun r => (σ r).1)| ≤ |C_f| * ∏ r, (1 + ‖σ r‖) ^ m_f :=
    abs_comp_le_prod_of_injective hfb norm_fst_le Function.injective_id
  set C_S0 : ℝ := |c_ξ| / (2 * Real.sqrt δ)
  set C_S1 : ℝ := (|L_X| + s_Y + 1) / (2 * Real.sqrt δ)
  have hS'_lin_le : ∀ v ∈ U_v, ∀ (w : K → ℝ) (p : E × ℝ),
      |S' v w p| ≤ (C_S0 + C_S1 * ∑ k, |w k|) * (1 + ‖p‖) ^ (n_X + 1) := by
    intro v hv w p
    refine (abs_sqrt_path_deriv_le hXb Y w c_ξ hδ (hδ_le v hv).1 (hδ_le v hv).2 p).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hYw : |Y ⬝ᵥ w| ≤ s_Y * ∑ k, |w k| := abs_dotProduct_le_mul_sum_abs
      (fun k => Finset.single_le_sum (f := fun j => |Y j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)) w
    have hw : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc 1 / (2 * Real.sqrt δ) * (|L_X| * (∑ k, |w k|) + |Y ⬝ᵥ w| + |c_ξ|)
        ≤ 1 / (2 * Real.sqrt δ) * (|c_ξ| + (|L_X| + s_Y + 1) * ∑ k, |w k|) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C_S0 + C_S1 * ∑ k, |w k| := by dsimp only [C_S0, C_S1]; ring
  -- Bounds and integrability for `F_w`, `D1_w`, `D2_w`:
  set F_w : ℝ → (K → ℝ) → ℝ := fun v w =>
    ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r))
      ∂(Measure.pi fun _ : R => ν v w)
  set D1_w : R → ℝ → (K → ℝ) → ℝ := fun i v w =>
    ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * S' v w (σ i) *
      (ψ_d i (S v w (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S v w (σ r)))
      ∂(Measure.pi fun _ : R => ν v w)
  set D2_w : ℝ → (K → ℝ) → ℝ := fun v w =>
    ∫ σ : Option R → E × ℝ, f (fun r => (σ (some r)).1) * S' v w (σ none) *
      (∏ r, ψ r (S v w (σ (some r)))) * deriv u (S v w (σ none))
      ∂(Measure.pi fun _ : Option R => ν v w)
  obtain ⟨A_m0, hAm0_nn, hI0⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal (K := K) (ι := R) μ hκ m_f
  obtain ⟨A_m1, hAm1_nn, hI1⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal
      (K := K) (ι := R) μ hκ (m_f + (n_X + 1))
  obtain ⟨A_m2, hAm2_nn, hI2⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal
      (K := K) (ι := Option R) μ hκ (m_f + (n_X + 1))
  have hS'_joint_R : ∀ (v : ℝ) (o : R),
      Measurable fun p : (K → ℝ) × (R → E × ℝ) => S' v p.1 (p.2 o) := fun v o => by
    have hdotX : Measurable fun p : (K → ℝ) × (R → E × ℝ) => X (p.2 o).1 ⬝ᵥ p.1 :=
      Finset.measurable_sum _ fun k _ =>
        ((hXm k).comp (measurable_fst.comp ((measurable_pi_apply o).comp measurable_snd))).mul
          ((measurable_pi_apply k).comp measurable_fst)
    have hdotY : Measurable fun p : (K → ℝ) × (R → E × ℝ) => Y ⬝ᵥ p.1 :=
      Finset.measurable_sum _ fun k _ =>
        measurable_const.mul ((measurable_pi_apply k).comp measurable_fst)
    have h1 : Measurable fun p : (K → ℝ) × (R → E × ℝ) =>
        (1 / (2 * Real.sqrt v)) * (X (p.2 o).1 ⬝ᵥ p.1) :=
      hdotX.const_mul _
    have h2 : Measurable fun p : (K → ℝ) × (R → E × ℝ) =>
        (1 / (2 * Real.sqrt (1 - v))) * (Y ⬝ᵥ p.1 + c_ξ * (p.2 o).2) :=
      (hdotY.add ((measurable_snd.comp ((measurable_pi_apply o).comp measurable_snd)).const_mul
        c_ξ)).const_mul _
    exact h1.sub h2
  have hS'_joint_O : ∀ (v : ℝ) (o : Option R),
      Measurable fun p : (K → ℝ) × (Option R → E × ℝ) => S' v p.1 (p.2 o) := fun v o => by
    have hdotX : Measurable fun p : (K → ℝ) × (Option R → E × ℝ) => X (p.2 o).1 ⬝ᵥ p.1 :=
      Finset.measurable_sum _ fun k _ =>
        ((hXm k).comp (measurable_fst.comp ((measurable_pi_apply o).comp measurable_snd))).mul
          ((measurable_pi_apply k).comp measurable_fst)
    have hdotY : Measurable fun p : (K → ℝ) × (Option R → E × ℝ) => Y ⬝ᵥ p.1 :=
      Finset.measurable_sum _ fun k _ =>
        measurable_const.mul ((measurable_pi_apply k).comp measurable_fst)
    have h1 : Measurable fun p : (K → ℝ) × (Option R → E × ℝ) =>
        (1 / (2 * Real.sqrt v)) * (X (p.2 o).1 ⬝ᵥ p.1) :=
      hdotX.const_mul _
    have h2 : Measurable fun p : (K → ℝ) × (Option R → E × ℝ) =>
        (1 / (2 * Real.sqrt (1 - v))) * (Y ⬝ᵥ p.1 + c_ξ * (p.2 o).2) :=
      (hdotY.add ((measurable_snd.comp ((measurable_pi_apply o).comp measurable_snd)).const_mul
        c_ξ)).const_mul _
    exact h1.sub h2
  have hFw_int : ∀ v ∈ U_v, Integrable (F_w v) γ_sh := fun v hv => by
    have heq : F_w v = fun w => ∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * ∏ r, ψ r (A_v v (σ r).1 ⬝ᵥ w + c_v v * (σ r).2)
        ∂(Measure.pi fun _ : R =>
          (μ.prod (gaussianReal 0 1)).tilted
            (fun p => E₀ p.1 + u (A_v v p.1 ⬝ᵥ w + c_v v * p.2))) := by
      funext w; dsimp only [F_w, ν]; simp_rw [hS_Av]
    rw [heq]
    refine (hI0 hB₀ hc₀ hE₀m hE₀_conf hE₀_low (A_v v) (hAvm v) hs_A (hAv_low v hv) (c_v v)
      hu hu0 hD₁
      ((hf.comp (measurable_pi_iff.2 fun r =>
        measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))).mul
        (Finset.measurable_prod _ fun r _ =>
          (hψd r).continuous.measurable.comp
            (measurable_dotProduct_add_mul_snd_apply (ι := R) (hAvm v) (c_v v) r)))
      (C₀ := |C_f| * C_ψ) (C₁ := 0) (by positivity) le_rfl fun w σ => ?_).2
    rw [zero_mul, add_zero, abs_mul]
    have hpr : |∏ r, ψ r (A_v v (σ r).1 ⬝ᵥ w + c_v v * (σ r).2)| ≤ C_ψ :=
      abs_prod_le_one_add_pow hM₀ M₁ _ fun r => A_v v (σ r).1 ⬝ᵥ w + c_v v * (σ r).2
    exact (mul_le_mul (hfb_p σ) hpr (abs_nonneg _) (by positivity)).trans_eq (by ring)
  -- Uniform bound on `|D1_w i v w|` and `|D2_w v w|` over `v ∈ U_v`:
  have hcv_le : ∀ v ∈ U_v, |c_v v| ≤ |c_ξ| := fun v hv => by
    dsimp only [c_v]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 (by linarith [(hv_Icc v hv).1]))
  have hD1_pt_int : ∀ (i : R) (v : ℝ), v ∈ U_v →
      (∀ w, |D1_w i v w| ≤
        (|C_f| * ((1 + |D₁|) * C_ψ) * C_S0 +
          |C_f| * ((1 + |D₁|) * C_ψ) * C_S1 * ∑ k, |w k|) * A_m1 ^ Fintype.card R *
          (1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_ξ|)) + 1 / 2)) ^
            ((m_f + (n_X + 1)) * Fintype.card R)) ∧
        Integrable (D1_w i v) γ_sh := fun i v hv => by
    have heq : D1_w i v = fun w => ∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * S' v w (σ i) *
          (ψ_d i (A_v v (σ i).1 ⬝ᵥ w + c_v v * (σ i).2) *
            ∏ r ∈ Finset.univ.erase i, ψ r (A_v v (σ r).1 ⬝ᵥ w + c_v v * (σ r).2))
        ∂(Measure.pi fun _ : R =>
          (μ.prod (gaussianReal 0 1)).tilted
            (fun p => E₀ p.1 + u (A_v v p.1 ⬝ᵥ w + c_v v * p.2))) := by
      funext w; dsimp only [D1_w, ν]; simp_rw [hS_Av]
    have hi_m := measurable_dotProduct_add_mul_snd_apply (ι := R) (hAvm v) (c_v v) i
    have hres := hI1 hB₀ hc₀ hE₀m hE₀_conf hE₀_low (A_v v) (hAvm v) hs_A (hAv_low v hv) (c_v v)
      hu hu0 hD₁
      (G := fun w σ => f (fun r => (σ r).1) * S' v w (σ i) *
        (ψ_d i (A_v v (σ i).1 ⬝ᵥ w + c_v v * (σ i).2) *
          ∏ r ∈ Finset.univ.erase i, ψ r (A_v v (σ r).1 ⬝ᵥ w + c_v v * (σ r).2)))
      (((hf.comp (measurable_pi_iff.2 fun r =>
        measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))).mul
        (hS'_joint_R v i)).mul
        ((((measurable_deriv (ψ i)).comp hi_m).add
          (((hψd i).continuous.measurable.comp hi_m).mul
            ((measurable_deriv u).comp hi_m))).mul
          (Finset.measurable_prod _ fun r _ =>
            (hψd r).continuous.measurable.comp
              (measurable_dotProduct_add_mul_snd_apply (ι := R) (hAvm v) (c_v v) r))))
      (C₀ := |C_f| * ((1 + |D₁|) * C_ψ) * C_S0)
      (C₁ := |C_f| * ((1 + |D₁|) * C_ψ) * C_S1)
      (by positivity) (by positivity) fun w σ => by
        rw [mul_assoc (f _)]
        have hψd_le : |ψ_d i (A_v v (σ i).1 ⬝ᵥ w + c_v v * (σ i).2) *
            ∏ r ∈ Finset.univ.erase i, ψ r (A_v v (σ r).1 ⬝ᵥ w + c_v v * (σ r).2)| ≤
            (1 + |D₁|) * C_ψ := by
          exact abs_tiltedDeriv_mul_prod_erase_le hM₀ hM₁ hD₁ i fun r =>
            A_v v (σ r).1 ⬝ᵥ w + c_v v * (σ r).2
        have hS1 : |S' v w (σ i) *
            (ψ_d i (A_v v (σ i).1 ⬝ᵥ w + c_v v * (σ i).2) *
              ∏ r ∈ Finset.univ.erase i, ψ r (A_v v (σ r).1 ⬝ᵥ w + c_v v * (σ r).2))| ≤
            (((1 + |D₁|) * C_ψ) * (C_S0 + C_S1 * ∑ k, |w k|)) *
              ∏ r, (1 + ‖σ r‖) ^ (n_X + 1) := by
          rw [abs_mul]
          have hx : |S' v w (σ i)| ≤
              (C_S0 + C_S1 * ∑ k, |w k|) * ∏ r, (1 + ‖σ r‖) ^ (n_X + 1) :=
            (hS'_lin_le v hv w (σ i)).trans (mul_le_mul_of_nonneg_left
              (one_add_norm_pow_le_prod σ (n_X + 1) i) (by
                have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
                positivity))
          exact (mul_le_mul hx hψd_le (abs_nonneg _) (by
            have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
            positivity)).trans_eq (by ring)
        exact (abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) hS1).trans_eq (by ring)
    refine ⟨fun w => ?_, heq.symm ▸ hres.2⟩
    rw [heq]
    refine (hres.1 w).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
      have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity) ?_ _) (by
      have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity)
    linarith [mul_le_mul_of_nonneg_left (hcv_le v hv) (abs_nonneg D₁)]
  have hD2_pt_int : ∀ v ∈ U_v,
      (∀ w, |D2_w v w| ≤
        (|C_f| * (C_ψ * |D₁|) * C_S0 +
          |C_f| * (C_ψ * |D₁|) * C_S1 * ∑ k, |w k|) * A_m2 ^ Fintype.card (Option R) *
          (1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_ξ|)) + 1 / 2)) ^
            ((m_f + (n_X + 1)) * Fintype.card (Option R))) ∧
        Integrable (D2_w v) γ_sh := fun v hv => by
    have heq : D2_w v = fun w => ∫ σ : Option R → E × ℝ,
        f (fun r => (σ (some r)).1) * S' v w (σ none) *
          (∏ r, ψ r (A_v v (σ (some r)).1 ⬝ᵥ w + c_v v * (σ (some r)).2)) *
          deriv u (A_v v (σ none).1 ⬝ᵥ w + c_v v * (σ none).2)
        ∂(Measure.pi fun _ : Option R =>
          (μ.prod (gaussianReal 0 1)).tilted
            (fun p => E₀ p.1 + u (A_v v p.1 ⬝ᵥ w + c_v v * p.2))) := by
      funext w; dsimp only [D2_w, ν]; simp_rw [hS_Av]
    have hres := hI2 hB₀ hc₀ hE₀m hE₀_conf hE₀_low (A_v v) (hAvm v) hs_A (hAv_low v hv) (c_v v)
      hu hu0 hD₁
      (G := fun w σ => f (fun r => (σ (some r)).1) * S' v w (σ none) *
        (∏ r, ψ r (A_v v (σ (some r)).1 ⬝ᵥ w + c_v v * (σ (some r)).2)) *
        deriv u (A_v v (σ none).1 ⬝ᵥ w + c_v v * (σ none).2))
      ((((hf.comp (measurable_pi_iff.2 fun r =>
        measurable_fst.comp ((measurable_pi_apply (some r)).comp measurable_snd))).mul
        (hS'_joint_O v none)).mul
        (Finset.measurable_prod _ fun r _ =>
          (hψd r).continuous.measurable.comp
            (measurable_dotProduct_add_mul_snd_apply (ι := Option R)
              (hAvm v) (c_v v) (some r)))).mul
        ((measurable_deriv u).comp
          (measurable_dotProduct_add_mul_snd_apply (ι := Option R) (hAvm v) (c_v v) none)))
      (C₀ := |C_f| * (C_ψ * |D₁|) * C_S0)
      (C₁ := |C_f| * (C_ψ * |D₁|) * C_S1)
      (by positivity) (by positivity) fun w σ => by
        rw [mul_assoc, mul_assoc]
        have hf_o : |f (fun r => (σ (some r)).1)| ≤ |C_f| * ∏ o, (1 + ‖σ o‖) ^ m_f :=
          abs_comp_some_le_prod hfb_p σ
        have hpr : |(∏ r, ψ r (A_v v (σ (some r)).1 ⬝ᵥ w + c_v v * (σ (some r)).2)) *
            deriv u (A_v v (σ none).1 ⬝ᵥ w + c_v v * (σ none).2)| ≤ C_ψ * |D₁| := by
          rw [abs_mul]
          exact mul_le_mul
            (abs_prod_le_one_add_pow hM₀ M₁ _ fun r =>
              A_v v (σ (some r)).1 ⬝ᵥ w + c_v v * (σ (some r)).2)
            ((hD₁ _).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
        have hS2 : |S' v w (σ none) *
            ((∏ r, ψ r (A_v v (σ (some r)).1 ⬝ᵥ w + c_v v * (σ (some r)).2)) *
              deriv u (A_v v (σ none).1 ⬝ᵥ w + c_v v * (σ none).2))| ≤
            ((C_ψ * |D₁|) * (C_S0 + C_S1 * ∑ k, |w k|)) *
              ∏ o, (1 + ‖σ o‖) ^ (n_X + 1) := by
          rw [abs_mul]
          have hx : |S' v w (σ none)| ≤
              (C_S0 + C_S1 * ∑ k, |w k|) * ∏ o, (1 + ‖σ o‖) ^ (n_X + 1) :=
            (hS'_lin_le v hv w (σ none)).trans (mul_le_mul_of_nonneg_left
              (one_add_norm_pow_le_prod σ (n_X + 1) none) (by
                have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
                positivity))
          exact (mul_le_mul hx hpr (abs_nonneg _) (by
            have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
            positivity)).trans_eq (by ring)
        exact (abs_mul_le_mul_prod_one_add_norm_pow hf_o hS2).trans_eq (by ring)
    refine ⟨fun w => ?_, heq.symm ▸ hres.2⟩
    rw [heq]
    refine (hres.1 w).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
      have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity) ?_ _) (by
      have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity)
    linarith [mul_le_mul_of_nonneg_left (hcv_le v hv) (abs_nonneg D₁)]
  -- Polynomial integrable majorant in `w`:
  set B_base : (K → ℝ) → ℝ := fun w =>
    1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_ξ|)) + 1 / 2)
  have hBbase_mem : ∀ deg : ℕ, Integrable (fun w => B_base w ^ deg) γ_sh := fun deg =>
    (integrable_const_add_mul_sum_abs_pow_pi_gaussianReal
      (1 + B₀ + c₀ + |u 0| + |D₁| * |c_ξ| + 1 / 2) (|D₁| * s_A) deg).congr
      (ae_of_all _ fun w => by dsimp only [B_base]; ring)
  set b1_dom : (K → ℝ) → ℝ := fun w =>
    (|C_f| * ((1 + |D₁|) * C_ψ) * C_S0 +
      |C_f| * ((1 + |D₁|) * C_ψ) * C_S1 * ∑ k, |w k|) * A_m1 ^ Fintype.card R *
      B_base w ^ ((m_f + (n_X + 1)) * Fintype.card R)
  set b2_dom : (K → ℝ) → ℝ := fun w =>
    (|C_f| * (C_ψ * |D₁|) * C_S0 +
      |C_f| * (C_ψ * |D₁|) * C_S1 * ∑ k, |w k|) * A_m2 ^ Fintype.card (Option R) *
      B_base w ^ ((m_f + (n_X + 1)) * Fintype.card (Option R))
  have hpoly_int : ∀ (a₀ a₁ c_m : ℝ) (deg : ℕ), 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ c_m →
      Integrable (fun w : K → ℝ => (a₀ + a₁ * ∑ k, |w k|) * c_m * B_base w ^ deg) γ_sh := by
    intro a₀ a₁ c_m deg ha₀ ha₁ hcm
    set M_lin : ℝ := 1 + a₀ + a₁
    have h_w_mem : MemLp (fun w : K → ℝ => a₀ + a₁ * ∑ k, |w k|) 2 γ_sh :=
      memLp_const_add_mul_sum_abs_pi_gaussianReal a₀ a₁ 2
    have h_B_mem : MemLp (fun w : K → ℝ => c_m * B_base w ^ deg) 2 γ_sh := by
      have hsq : Integrable (fun w => (B_base w ^ deg) ^ 2) γ_sh := by
        simpa only [← pow_mul] using hBbase_mem (deg * 2)
      have hm_B : Measurable (fun w => B_base w ^ deg) := by
        dsimp only [B_base]
        fun_prop
      exact ((memLp_two_iff_integrable_sq hm_B.aestronglyMeasurable).2 hsq).const_mul c_m
    exact (h_w_mem.integrable_mul h_B_mem).congr (ae_of_all _ fun w => by
      change (a₀ + a₁ * ∑ k, |w k|) * (c_m * B_base w ^ deg) =
        (a₀ + a₁ * ∑ k, |w k|) * c_m * B_base w ^ deg
      ring)
  have hb1_i : Integrable b1_dom γ_sh :=
    hpoly_int _ _ _ _ (by positivity) (by positivity) (by positivity)
  have hb2_i : Integrable b2_dom γ_sh :=
    hpoly_int _ _ _ _ (by positivity) (by positivity) (by positivity)
  have hF'v0_m : AEStronglyMeasurable
      (fun w => (∑ i : R, D1_w i v₀ w) - (Fintype.card R : ℝ) * D2_w v₀ w) γ_sh :=
    ((integrable_finsetSum _ fun i _ => (hD1_pt_int i v₀ hv₀_mem).2).sub
      ((hD2_pt_int v₀ hv₀_mem).2.const_mul _)).aestronglyMeasurable
  have hd_w := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ_sh)
    (F := F_w)
    (F' := fun v w => (∑ i : R, D1_w i v w) - (Fintype.card R : ℝ) * D2_w v w)
    (s := U_v) hUv_nhds
    (eventually_of_mem hUv_nhds fun v hv => (hFw_int v hv).aestronglyMeasurable)
    (hFw_int v₀ hv₀_mem) hF'v0_m
    (bound := fun w => (Fintype.card R : ℝ) * b1_dom w + (Fintype.card R : ℝ) * b2_dom w)
    (ae_of_all _ fun w v hv => by
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact Finset.abs_sum_le_card_mul_of_abs_le _ fun i => (hD1_pt_int i v hv).1 w
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((hD2_pt_int v hv).1 w) (Nat.cast_nonneg _))
    ((hb1_i.const_mul _).add (hb2_i.const_mul _))
    (ae_of_all _ fun w v hv =>
      hasDerivAt_pi_tilted_prod_gaussianReal_sqrt_w μ hκ hB₀ hE₀m hE₀_conf X Y hXm hXb c_ξ
        hu hu0 hD₁ ψ hψd hM₀ hM₁ hf hfb w
        ⟨hδ.trans_le (hδ_le v hv).1, by linarith [(hδ_le v hv).2, hδ]⟩)).2
  refine hd_w.congr_deriv ?_
  rw [integral_sub (integrable_finsetSum _ fun i _ => (hD1_pt_int i v₀ hv₀_mem).2)
      ((hD2_pt_int v₀ hv₀_mem).2.const_mul _),
    integral_finsetSum _ fun i _ => (hD1_pt_int i v₀ hv₀_mem).2,
    integral_const_mul]

/-- One bound `B ≥ 1` for `ψ r`, `u'`, the first two derivatives of `ψ r * exp u` relative to
`exp u`, and the second derivative of `exp u` relative to `exp u`. -/
private theorem exists_one_le_abs_tiltedDeriv_le {R : Type*} {ψ : R → ℝ → ℝ} {u : ℝ → ℝ}
    {M₀ M₁ M₂ D₁ D₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ r x, |ψ r x| ≤ B) ∧ (∀ r x, |deriv (ψ r) x| ≤ B) ∧
      (∀ x, |deriv u x| ≤ B) ∧ (∀ x, |deriv (deriv u) x| ≤ B) ∧
      (∀ r x, |deriv (ψ r) x + ψ r x * deriv u x| ≤ B) ∧
      (∀ r x, |deriv (deriv (ψ r)) x + 2 * deriv (ψ r) x * deriv u x +
        ψ r x * deriv (deriv u) x + ψ r x * deriv u x ^ 2| ≤ B) ∧
      ∀ x, |deriv (deriv u) x + deriv u x ^ 2| ≤ B := by
  set b : ℝ := 1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|
  have hb1 : 1 ≤ b := by simp only [b, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  have h (y M : ℝ) (hy : |y| ≤ M) (hM : |M| ≤ b) : |y| ≤ b := hy.trans ((le_abs_self M).trans hM)
  have hs := And.intro (abs_nonneg M₀) (And.intro (abs_nonneg M₁) (And.intro (abs_nonneg M₂)
    (And.intro (abs_nonneg D₁) (abs_nonneg D₂))))
  have h0 (r x) := h _ _ (hM₀ r x) (by linarith)
  have h1 (r x) := h _ _ (hM₁ r x) (by linarith)
  have h2 (r x) := h _ _ (hM₂ r x) (by linarith)
  have d1 (x) := h _ _ (hD₁ x) (by linarith)
  have d2 (x) := h _ _ (hD₂ x) (by linarith)
  have hb2 : b ≤ b * b := le_mul_of_one_le_left (by linarith) hb1
  have hb3 : b * b ≤ b * b * b := le_mul_of_one_le_right (by nlinarith) hb1
  have d11 (x) : |deriv u x ^ 2| ≤ b * b := by
    rw [sq]
    exact abs_mul_le_mul_of_abs_le (d1 x) (d1 x)
  refine ⟨5 * (b * b * b), by linarith, fun r x => (h0 r x).trans (by linarith),
    fun r x => (h1 r x).trans (by linarith), fun x => (d1 x).trans (by linarith),
    fun x => (d2 x).trans (by linarith), fun r x => ?_, fun r x => ?_, fun x => ?_⟩
  · have := abs_mul_le_mul_of_abs_le (h0 r x) (d1 x)
    linarith [abs_add_le (deriv (ψ r) x) (ψ r x * deriv u x), h1 r x]
  · have e1 : |2 * deriv (ψ r) x * deriv u x| ≤ 2 * (b * b) := by
      rw [mul_assoc, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_mul_le_mul_of_abs_le (h1 r x) (d1 x)) zero_le_two
    have e2 := abs_mul_le_mul_of_abs_le (h0 r x) (d2 x)
    have e3 := abs_mul_le_mul_of_abs_le (h0 r x) (d11 x)
    rw [← mul_assoc] at e3
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (h2 r x) e1)) e2)) e3).trans (by linarith))
  · linarith [abs_add_le (deriv (deriv u) x) (deriv u x ^ 2), d2 x, d11 x]

/-- A constant factor of the observable leaves a disorder average of tilted replica averages. -/
private theorem integral_integral_pi_tilted_eq_const_mul {W ι α : Type*} [MeasurableSpace W]
    [MeasurableSpace α] [Fintype ι] {γ : Measure W} {ρ : Measure α} {e e' : W → α → ℝ}
    (he : ∀ w p, e w p = e' w p) {c : ℝ} {G H : W → (ι → α) → ℝ}
    (h : ∀ w σ, G w σ = c * H w σ) :
    ∫ w, ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ρ.tilted (e w)) ∂γ =
      c * ∫ w, ∫ σ, H w σ ∂(Measure.pi fun _ : ι => ρ.tilted (e' w)) ∂γ := by
  obtain rfl : e = e' := funext₂ he
  simp_rw [h, integral_const_mul]

/-- The algebra which combines the integrations by parts of the `R`-replica terms and of the
normalization term. -/
private theorem sum_sub_mul_eq_half_mul [Fintype R] [DecidableEq R] {n L' D' Q : ℝ}
    {L D F F' : R → ℝ} {O : R → R → ℝ}
    (h : ∀ i, L i = 1 / 2 * D i + ∑ j ∈ Finset.univ.erase i, 1 / 2 * O i j - n * (1 / 2 * F i))
    (h' : L' = 1 / 2 * D' + ∑ j, 1 / 2 * F' j - (n + 1) * (1 / 2 * Q)) :
    ∑ i, L i - n * L' = 1 / 2 * (∑ i, D i + ∑ i, ∑ j ∈ Finset.univ.erase i, O i j -
      n * ∑ i, F i - n * D' - n * ∑ j, F' j + n * (n + 1) * Q) := by
  simp only [h, h', Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Derivative in `v ∈ (0, 1)` and Gaussian integration by parts at fixed confined base energy
`E₀`:** differentiating `v ↦ ∫ w, ⟨f(σ.1) ∏_r ψ_r(S_v(w, σ_r))⟩ ∂γ_sh` at `v₀ ∈ (0, 1)` and
applying `stein_pi_tilted_prod_gaussianReal` to both the `R`-replica sum and the `Option R`
normalizer term produces the five-group continuous-spin covariance formula (diagonal `R` sum,
off-diagonal `R` pair sum, two `Option R` fresh-replica sums, and `Option (Option R)` double-fresh
term). -/
theorem hasDerivAt_integral_pi_tilted_prod_gaussianReal_sqrt [Fintype K] [Fintype R]
    [DecidableEq R] {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀)
    {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    (hu0 : ∀ x, u x ≤ 0) {D₁ D₂ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let ν (v : ℝ) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S v w p))
    let C_off (x y : E) : ℝ := X x ⬝ᵥ X y - Y ⬝ᵥ Y
    let C_diag (x : E) : ℝ := X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c_ξ ^ 2)
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    let ψ_dd (r : R) (x : ℝ) : ℝ :=
      deriv (deriv (ψ r)) x + 2 * deriv (ψ r) x * deriv u x +
        ψ r x * deriv (deriv u) x + ψ r x * deriv u x ^ 2
    HasDerivAt
      (fun v => ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r))
        ∂(Measure.pi fun _ : R => ν v w) ∂γ_sh)
      ((1 / 2) * (
        (∑ i : R, ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * C_diag (σ i).1 *
            (ψ_dd i (S v₀ w (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S v₀ w (σ r)))
          ∂(Measure.pi fun _ : R => ν v₀ w) ∂γ_sh) +
        (∑ i : R, ∑ j ∈ Finset.univ.erase i, ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * C_off (σ i).1 (σ j).1 *
            (ψ_d i (S v₀ w (σ i)) * ψ_d j (S v₀ w (σ j)) *
              ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S v₀ w (σ r)))
          ∂(Measure.pi fun _ : R => ν v₀ w) ∂γ_sh) -
        (Fintype.card R : ℝ) * ∑ i : R, ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * C_off (σ (some i)).1 (σ none).1 *
            (ψ_d i (S v₀ w (σ (some i))) *
              ∏ r ∈ Finset.univ.erase i, ψ r (S v₀ w (σ (some r)))) *
            deriv u (S v₀ w (σ none))
          ∂(Measure.pi fun _ : Option R => ν v₀ w) ∂γ_sh -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * C_diag (σ none).1 *
            (∏ r, ψ r (S v₀ w (σ (some r)))) *
            (deriv (deriv u) (S v₀ w (σ none)) + deriv u (S v₀ w (σ none)) ^ 2)
          ∂(Measure.pi fun _ : Option R => ν v₀ w) ∂γ_sh -
        (Fintype.card R : ℝ) * ∑ j : R, ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * C_off (σ none).1 (σ (some j)).1 *
            (ψ_d j (S v₀ w (σ (some j))) *
              ∏ r ∈ Finset.univ.erase j, ψ r (S v₀ w (σ (some r)))) *
            deriv u (S v₀ w (σ none))
          ∂(Measure.pi fun _ : Option R => ν v₀ w) ∂γ_sh +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
          ∫ w, ∫ σ : Option (Option R) → E × ℝ,
            f (fun r => (σ (some (some r))).1) * C_off (σ none).1 (σ (some none)).1 *
              (∏ r, ψ r (S v₀ w (σ (some (some r))))) *
              deriv u (S v₀ w (σ none)) * deriv u (S v₀ w (σ (some none)))
            ∂(Measure.pi fun _ : Option (Option R) => ν v₀ w) ∂γ_sh))
      v₀ := by
  intro γ_sh S ν C_off C_diag ψ_d ψ_dd
  have hc₀ : 0 ≤ c₀ := nonneg_of_confining_of_neg_le hE₀_conf hE₀_low
  have hd_w := hasDerivAt_integral_w_pi_tilted_prod_gaussianReal_sqrt μ hκ hB₀ hc₀ hE₀m
    hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ ψ hψd hM₀ hM₁ hf hfb hv₀
  refine hd_w.congr_deriv ?_
  have hv₀_pos : 0 < v₀ := hv₀.1
  have h1v₀_pos : 0 < 1 - v₀ := sub_pos.2 hv₀.2
  set A_0 : E → K → ℝ := fun x k => Real.sqrt v₀ * X x k + Real.sqrt (1 - v₀) * Y k
  set B_0 : E → K → ℝ := fun x k =>
    (1 / (2 * Real.sqrt v₀)) * X x k - (1 / (2 * Real.sqrt (1 - v₀))) * Y k
  set c_A0 : ℝ := Real.sqrt (1 - v₀) * c_ξ
  set c_B0 : ℝ := -(1 / (2 * Real.sqrt (1 - v₀))) * c_ξ
  have hA0m : ∀ k, Measurable fun x => A_0 x k := fun k =>
    ((hXm k).const_mul _).add measurable_const
  have hB0m : ∀ k, Measurable fun x => B_0 x k := fun k =>
    ((hXm k).const_mul _).sub measurable_const
  set s_Y : ℝ := ∑ k : K, |Y k|
  have hsY0 : 0 ≤ s_Y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA0b : ∀ k x, |A_0 x k| ≤ (|L_X| + s_Y) * (1 + ‖x‖) ^ n_X := fun k x => by
    have hs1 : Real.sqrt v₀ ≤ 1 := Real.sqrt_le_one.2 hv₀.2.le
    have hs2 : Real.sqrt (1 - v₀) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ n_X := one_le_pow₀ (by linarith [norm_nonneg x])
    have hY1 : |Y k| ≤ s_Y * (1 + ‖x‖) ^ n_X :=
      (Finset.single_le_sum (f := fun j => |Y j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)).trans (le_mul_of_one_le_right hsY0 h1)
    dsimp only [A_0]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt v₀ * |X x k| + Real.sqrt (1 - v₀) * |Y k|
        ≤ 1 * (|L_X| * (1 + ‖x‖) ^ n_X) + 1 * (s_Y * (1 + ‖x‖) ^ n_X) :=
          add_le_add
            (mul_le_mul hs1 ((hXb k x).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
              (by positivity))) (abs_nonneg _) zero_le_one)
            (mul_le_mul hs2 hY1 (abs_nonneg _) zero_le_one)
      _ = (|L_X| + s_Y) * (1 + ‖x‖) ^ n_X := by ring
  set C_B0 : ℝ := |1 / (2 * Real.sqrt v₀)| * |L_X| + |1 / (2 * Real.sqrt (1 - v₀))| * s_Y
  have hB0b : ∀ k x, |B_0 x k| ≤ C_B0 * (1 + ‖x‖) ^ n_X := fun k x => by
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ n_X := one_le_pow₀ (by linarith [norm_nonneg x])
    have hY1 : |Y k| ≤ s_Y * (1 + ‖x‖) ^ n_X :=
      (Finset.single_le_sum (f := fun j => |Y j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)).trans (le_mul_of_one_le_right hsY0 h1)
    dsimp only [B_0]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |1 / (2 * Real.sqrt v₀)| * |X x k| + |1 / (2 * Real.sqrt (1 - v₀))| * |Y k|
        ≤ |1 / (2 * Real.sqrt v₀)| * (|L_X| * (1 + ‖x‖) ^ n_X) +
            |1 / (2 * Real.sqrt (1 - v₀))| * (s_Y * (1 + ‖x‖) ^ n_X) :=
          add_le_add
            (mul_le_mul_of_nonneg_left ((hXb k x).trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hY1 (abs_nonneg _))
      _ = C_B0 * (1 + ‖x‖) ^ n_X := by dsimp only [C_B0]; ring
  have hS_eq : ∀ w p, S v₀ w p = A_0 p.1 ⬝ᵥ w + c_A0 * p.2 := fun w p => by
    dsimp only [S, A_0, c_A0, dotProduct]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have hS'_eq : ∀ (w : K → ℝ) (p : E × ℝ),
      (1 / (2 * Real.sqrt v₀)) * (X p.1 ⬝ᵥ w) -
        (1 / (2 * Real.sqrt (1 - v₀))) * (Y ⬝ᵥ w + c_ξ * p.2) =
      B_0 p.1 ⬝ᵥ w + c_B0 * p.2 := fun w p => by
    dsimp only [B_0, c_B0, dotProduct]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  -- Covariance identities:
  have hdot_off : ∀ x y : E, B_0 x ⬝ᵥ A_0 y = (1 / 2) * C_off x y := by
    intro x y
    have hxy := horth x
    have hyx : Y ⬝ᵥ X y = 0 := by rw [dotProduct_comm, horth y]
    have hexp : B_0 x ⬝ᵥ A_0 y =
        ((1 / (2 * Real.sqrt v₀)) * Real.sqrt v₀) * (X x ⬝ᵥ X y) +
        ((1 / (2 * Real.sqrt v₀)) * Real.sqrt (1 - v₀)) * (X x ⬝ᵥ Y) -
        ((1 / (2 * Real.sqrt (1 - v₀))) * Real.sqrt v₀) * (Y ⬝ᵥ X y) -
        ((1 / (2 * Real.sqrt (1 - v₀))) * Real.sqrt (1 - v₀)) * (Y ⬝ᵥ Y) := by
      simp only [B_0, A_0, dotProduct, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hv_ne : Real.sqrt v₀ ≠ 0 := (Real.sqrt_pos.2 hv₀_pos).ne'
    have h1v_ne : Real.sqrt (1 - v₀) ≠ 0 := (Real.sqrt_pos.2 h1v₀_pos).ne'
    rw [hexp, hxy, hyx, mul_zero, mul_zero]
    dsimp only [C_off]
    field_simp
    ring
  have hdot_diag : ∀ x : E, B_0 x ⬝ᵥ A_0 x + c_B0 * c_A0 = (1 / 2) * C_diag x := by
    intro x
    have h1v_ne : Real.sqrt (1 - v₀) ≠ 0 := (Real.sqrt_pos.2 h1v₀_pos).ne'
    have hc : c_B0 * c_A0 = -(1 / 2) * c_ξ ^ 2 := by
      dsimp only [c_B0, c_A0]
      field_simp
    rw [hdot_off x x, hc]
    dsimp only [C_off, C_diag]
    ring
  -- Regularity and bounds of `ψ_d`:
  obtain ⟨B, -, hψB, hψ'B, hu'B, hu''B, hψdB, hψddB, -⟩ :=
    exists_one_le_abs_tiltedDeriv_le hM₀ hM₁ hM₂ hD₁ hD₂
  have hψd_der (r x) : deriv (ψ_d r) x = ψ_dd r x - ψ_d r x * deriv u x := by
    refine ((hψ₂d r x).hasDerivAt.add
      ((hψd r x).hasDerivAt.mul (hu₂ x).hasDerivAt)).deriv.trans ?_
    dsimp only [ψ_d, ψ_dd]
    ring
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hu'B 0)
  -- 1. Stein IBP on each `i : R` term, for the factors `ψ` with `ψ i` replaced by `ψ_d i`:
  have hself (i : R) : Function.update ψ i (ψ_d i) i = ψ_d i := Function.update_self ..
  have hne {i r : R} (hr : r ≠ i) : Function.update ψ i (ψ_d i) r = ψ r :=
    Function.update_of_ne hr ..
  have hprod {i : R} {s : Finset R} (hs : i ∉ s) (x : R → ℝ) :
      ∏ r ∈ s, Function.update ψ i (ψ_d i) r (x r) = ∏ r ∈ s, ψ r (x r) :=
    Finset.prod_congr rfl fun r hr => by rw [hne (ne_of_mem_of_not_mem hr hs)]
  have hprod' (i : R) (x : R → ℝ) : ∏ r, Function.update ψ i (ψ_d i) r (x r) =
      ψ_d i (x i) * ∏ r ∈ Finset.univ.erase i, ψ r (x r) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hself, hprod (Finset.notMem_erase _ _)]
  have h_term1 (i : R) := by
    have hst := (stein_pi_tilted_prod_gaussianReal μ hκ hB₀ hE₀m hE₀_conf hE₀_low
      A_0 B_0 hA0m hB0m hA0b hB0b c_A0 c_B0 hu hu0 hD₁ (Function.update ψ i (ψ_d i))
      (fun r => by
        rcases eq_or_ne r i with rfl | hr
        · rw [hself]
          exact (hψ₂d r).add ((hψd r).mul hu₂)
        · rw [hne hr]
          exact hψd r)
      (M₀ := B) (M₁ := B + B * B) (fun r x => by
        rcases eq_or_ne r i with rfl | hr
        · rw [hself]
          exact hψdB r x
        · rw [hne hr]
          exact hψB r x)
      (fun r x => by
        rcases eq_or_ne r i with rfl | hr
        · rw [hself, hψd_der]
          exact (abs_sub _ _).trans
            (add_le_add (hψddB r x) (abs_mul_le_mul_of_abs_le (hψdB r x) (hu'B x)))
        · rw [hne hr]
          exact (hψ'B r x).trans (le_add_of_nonneg_right (mul_nonneg hB0 hB0)))
      hf hfb i).2.2.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hst
    exact hst
  -- 2. Stein IBP on the `Option R` normalizer term at `i₀ = none`:
  have herase (j : R) : (Finset.univ : Finset (Option R)).erase (some j) =
      Finset.insertNone (Finset.univ.erase j) := by
    ext (_ | r) <;> simp
  have herase' : (Finset.univ : Finset (Option R)).erase none =
      Finset.univ.map Function.Embedding.some := by
    ext (_ | r) <;> simp
  have h_term2 := (stein_pi_tilted_prod_gaussianReal (R := Option R) μ hκ hB₀ hE₀m hE₀_conf
    hE₀_low A_0 B_0 hA0m hB0m hA0b hB0b c_A0 c_B0 hu hu0 hD₁
    (fun o => o.elim (deriv u) ψ) (by rintro (_ | r); exacts [hu₂, hψd r])
    (M₀ := B) (M₁ := B) (by rintro (_ | r) x; exacts [hu'B x, hψB r x])
    (by rintro (_ | r) x; exacts [hu''B x, hψ'B r x])
    (f := fun a => f fun r => a (some r))
    (hf.comp (measurable_pi_iff.2 fun r => measurable_pi_apply (some r)))
    (abs_comp_some_le_prod fun b => (hfb b).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Finset.prod_nonneg fun _ _ => by positivity))) none).2.2.2
  rw [Fintype.sum_option, Fintype.card_option, Nat.cast_add, Nat.cast_one] at h_term2
  have he (w p) : E₀ p.1 + u (A_0 p.1 ⬝ᵥ w + c_A0 * p.2) = E₀ p.1 + u (S v₀ w p) := by rw [hS_eq]
  have hS_eq' (w : K → ℝ) (p : E × ℝ) := hS_eq w p
  dsimp only [S] at hS_eq'
  refine sum_sub_mul_eq_half_mul (fun i => ?_) ?_
  · refine (((integral_integral_pi_tilted_eq_const_mul (c := 1) (fun w p => (he w p).symm)
      fun w σ => ?_).trans (one_mul _)).trans (h_term1 i)).trans
      (congrArg₂ _ (congrArg₂ _ (integral_integral_pi_tilted_eq_const_mul he fun w σ => ?_)
        (Finset.sum_congr rfl fun j hj => integral_integral_pi_tilted_eq_const_mul he
          fun w σ => ?_))
        (congrArg _ (integral_integral_pi_tilted_eq_const_mul he fun w σ => ?_)))
    · simp only [hS_eq', hS'_eq, hprod', one_mul]
      ring
    · simp only [↓reduceIte, hself, hdot_diag, hψd_der, hprod (Finset.notMem_erase _ _), ← hS_eq']
      ring
    · have hji := Finset.ne_of_mem_erase hj
      beta_reduce
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hji.symm, Finset.mem_univ i⟩),
        Finset.erase_right_comm, hprod (fun h => (Finset.notMem_erase i _)
          (Finset.mem_of_mem_erase h)), ite_eq_right hji, add_zero, hdot_off, hne hji, hself]
      simp only [← hS_eq']
      ring
    · simp only [hdot_off, hprod', ← hS_eq']
      ring
  · refine (((integral_integral_pi_tilted_eq_const_mul (c := 1) (fun w p => (he w p).symm)
      fun w σ => ?_).trans (one_mul _)).trans h_term2).trans
      (congrArg₂ _ (congrArg₂ _ (integral_integral_pi_tilted_eq_const_mul he fun w σ => ?_)
        (Finset.sum_congr rfl fun j hj => integral_integral_pi_tilted_eq_const_mul he
          fun w σ => ?_))
        (congrArg _ (integral_integral_pi_tilted_eq_const_mul he fun w σ => ?_)))
    · simp only [hS_eq', hS'_eq, Fintype.prod_option, Option.elim_none, Option.elim_some, one_mul]
      ring
    · simp only [↓reduceIte, hdot_diag, herase', Finset.prod_map, Function.Embedding.some_apply,
        Option.elim_none, Option.elim_some, ← hS_eq']
      ring
    · simp only [reduceCtorEq, ↓reduceIte, add_zero, hdot_off, herase, Finset.prod_insertNone,
        Option.elim_none, Option.elim_some, ← hS_eq']
      ring
    · have hC : C_off (σ (some none)).1 (σ none).1 = C_off (σ none).1 (σ (some none)).1 := by
        dsimp only [C_off]
        rw [dotProduct_comm]
      simp only [hdot_off, hC, Fintype.prod_option, Option.elim_none, Option.elim_some, ← hS_eq']
      ring

/-- Along the square-root path, the `w`- and replica-average of an observable of polynomial growth
is measurable, polynomially bounded and integrable in the old disorder. -/
theorem measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal
    {Ω ι : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [Fintype K] [Fintype ι]
    {κ : ℝ} (hκ : 0 < κ) {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω) (hc₀ : ∀ ω, 0 ≤ c₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁) (m : ℕ) :
    ∃ C_dom : ℝ, 0 ≤ C_dom ∧
      ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 →
      ∀ {G : (K → ℝ) → (ι → E × ℝ) → ℝ},
      Measurable (fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) →
      ∀ {C_G : ℝ}, 0 ≤ C_G →
      (∀ w σ, |G w σ| ≤ C_G * ∏ o, (1 + ‖σ o‖) ^ m) →
      let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
      let S (w : K → ℝ) (p : E × ℝ) : ℝ :=
        Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
      let ν (ω : Ω) (w : K → ℝ) : Measure (E × ℝ) :=
        (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ ω p.1 + u (S w p))
      let J (ω : Ω) : ℝ := ∫ w, ∫ σ : ι → E × ℝ, G w σ
        ∂(Measure.pi fun _ : ι => ν ω w) ∂γ_sh
      Measurable J ∧
        (∀ ω, |J ω| ≤ C_G * C_dom * (1 + B₀ ω + c₀ ω) ^ (m * Fintype.card ι)) ∧
        Integrable J P₀ := by
  have hum : Measurable u := hu.continuous.measurable
  set s_Y : ℝ := ∑ k : K, |Y k|
  set s_A : ℝ := |L_X| * 2 ^ n_X + s_Y
  have hs_A : 0 ≤ s_A := by positivity
  obtain ⟨A_m, hAm0, hIm⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal (K := K) (ι := ι) μ hκ m
  set γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
  set deg : ℕ := m * Fintype.card ι
  set W_fac : (K → ℝ) → ℝ := fun w =>
    1 + |u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_ξ|) + 1 / 2
  have hWfac_int : Integrable (fun w => W_fac w ^ deg) γ_sh :=
    (integrable_const_add_mul_sum_abs_pow_pi_gaussianReal
      (1 + |u 0| + |D₁| * |c_ξ| + 1 / 2) (|D₁| * s_A) deg).congr
      (ae_of_all _ fun w => by dsimp only [W_fac]; ring)
  set I_W : ℝ := ∫ w, W_fac w ^ deg ∂γ_sh
  refine ⟨A_m ^ Fintype.card ι * I_W, by positivity,
    fun {v} hv0 hv1 {G} hGm {C_G} hCG0 hGb => ?_⟩
  intro γ_sh' S ν J
  set A_v : E → K → ℝ := fun x k => Real.sqrt v * X x k + Real.sqrt (1 - v) * Y k
  set c_v : ℝ := Real.sqrt (1 - v) * c_ξ
  have hS_Av : ∀ w p, S w p = A_v p.1 ⬝ᵥ w + c_v * p.2 := fun w p => by
    dsimp only [S, A_v, c_v, dotProduct]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have hAvm : ∀ k, Measurable fun x => A_v x k := fun k =>
    ((hXm k).const_mul _).add measurable_const
  have hAv_low : ∀ k x, ‖x‖ ≤ 1 → |A_v x k| ≤ s_A := fun k x hx => by
    have hs1 : Real.sqrt v ≤ 1 := Real.sqrt_le_one.2 hv1
    have hs2 : Real.sqrt (1 - v) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have hX1 : |X x k| ≤ |L_X| * 2 ^ n_X :=
      (hXb k x).trans (mul_le_mul (le_abs_self _)
        (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) _)
        (by positivity) (abs_nonneg _))
    have hY1 : |Y k| ≤ s_Y :=
      Finset.single_le_sum (f := fun j => |Y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    dsimp only [A_v]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt v * |X x k| + Real.sqrt (1 - v) * |Y k|
        ≤ 1 * (|L_X| * 2 ^ n_X) + 1 * s_Y :=
          add_le_add (mul_le_mul hs1 hX1 (abs_nonneg _) zero_le_one)
            (mul_le_mul hs2 hY1 (abs_nonneg _) zero_le_one)
      _ = s_A := by dsimp only [s_A]; ring
  have hcv_le : |c_v| ≤ |c_ξ| := by
    dsimp only [c_v]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 (by linarith))
  have hJm : Measurable J := by
    have hν_eq : ∀ ω w, ν ω w = (μ.prod (volume : Measure ℝ)).tilted
        (fun p => E₀ ω p.1 + u (S w p) - p.2 ^ 2 / 2) :=
      fun ω w => tilted_prod_gaussianReal_zero_one μ _
    have he_joint : Measurable fun q : (Ω × (K → ℝ)) × (E × ℝ) =>
        E₀ q.1.1 q.2.1 + u (S q.1.2 q.2) - q.2.2 ^ 2 / 2 := by
      have hE1 : Measurable fun q : (Ω × (K → ℝ)) × (E × ℝ) => E₀ q.1.1 q.2.1 :=
        hE₀m.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))
      have hS1 : Measurable fun q : (Ω × (K → ℝ)) × (E × ℝ) => S q.1.2 q.2 := by
        simp_rw [hS_Av]
        have hdot : Measurable fun q : (Ω × (K → ℝ)) × (E × ℝ) => A_v q.2.1 ⬝ᵥ q.1.2 :=
          Finset.measurable_sum _ fun k _ =>
            ((hAvm k).comp (measurable_fst.comp measurable_snd)).mul
              ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))
        exact hdot.add ((measurable_snd.comp measurable_snd).const_mul c_v)
      exact (hE1.add (hum.comp hS1)).sub
        (((measurable_snd.comp measurable_snd).pow_const 2).div_const 2)
    have hG_joint : Measurable fun q : (Ω × (K → ℝ)) × (ι → E × ℝ) =>
        (fun p : Ω × (K → ℝ) => G p.2) q.1 q.2 :=
      hGm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h_inner_m := measurable_integral_pi_tilted
      (μ := μ.prod (volume : Measure ℝ))
      (E := fun (p : Ω × (K → ℝ)) (x : E × ℝ) => E₀ p.1 x.1 + u (S p.2 x) - x.2 ^ 2 / 2)
      (G := fun p : Ω × (K → ℝ) => G p.2) he_joint hG_joint
    have hJ_eq : J = fun ω => ∫ w,
        (∫ σ : ι → E × ℝ, G w σ ∂(Measure.pi fun _ : ι =>
          (μ.prod (volume : Measure ℝ)).tilted
            (fun p => E₀ ω p.1 + u (S w p) - p.2 ^ 2 / 2))) ∂γ_sh' := by
      funext ω; dsimp only [J]; simp_rw [hν_eq ω]
    rw [hJ_eq]
    exact (h_inner_m.stronglyMeasurable.integral_prod_right' (ν := γ_sh')).measurable
  have hJ_pt : ∀ ω, |J ω| ≤ C_G * (A_m ^ Fintype.card ι * I_W) *
      (1 + B₀ ω + c₀ ω) ^ deg := fun ω => by
    have hEω_m : Measurable (E₀ ω) := hE₀m.comp (measurable_const.prodMk measurable_id)
    have hres := hIm (hB₀ ω) (hc₀ ω) hEω_m (hE₀_conf ω) (hE₀_low ω) A_v hAvm hs_A hAv_low c_v
      hu hu0 hD₁ hGm hCG0 le_rfl (fun w σ => by simpa only [zero_mul, add_zero] using hGb w σ)
    have hν_Av : ∀ w, ν ω w = (μ.prod (gaussianReal 0 1)).tilted
        (fun p => E₀ ω p.1 + u (A_v p.1 ⬝ᵥ w + c_v * p.2)) := by
      intro w; dsimp only [ν]; simp_rw [hS_Av]
    have h_int_w : Integrable (fun w => ∫ σ : ι → E × ℝ, G w σ
        ∂(Measure.pi fun _ : ι => ν ω w)) γ_sh := by
      simp_rw [hν_Av]; exact hres.2
    have h_pt_w : ∀ w, |∫ σ : ι → E × ℝ, G w σ ∂(Measure.pi fun _ : ι => ν ω w)| ≤
        (C_G * A_m ^ Fintype.card ι * (1 + B₀ ω + c₀ ω) ^ deg) * W_fac w ^ deg := fun w => by
      have hw1 := hres.1 w
      simp only [zero_mul, add_zero, ← hν_Av w] at hw1
      refine hw1.trans ?_
      have hbase_prod :
          1 + B₀ ω + (c₀ ω + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_v|)) + 1 / 2) ≤
          (1 + B₀ ω + c₀ ω) * W_fac w := by
        dsimp only [W_fac]
        have hBc : 0 ≤ B₀ ω + c₀ ω := add_nonneg (hB₀ ω) (hc₀ ω)
        have hU_nn : 0 ≤ |u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_ξ|) + 1 / 2 := by positivity
        have hcv_d := mul_le_mul_of_nonneg_left hcv_le (abs_nonneg D₁)
        nlinarith [mul_nonneg hBc hU_nn]
      have hpow_le := pow_le_pow_left₀ (by
        have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have := hB₀ ω; have := hc₀ ω; positivity) hbase_prod deg
      rw [mul_pow] at hpow_le
      calc C_G * A_m ^ Fintype.card ι *
              (1 + B₀ ω + (c₀ ω + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_v|)) + 1 / 2)) ^ deg
          ≤ C_G * A_m ^ Fintype.card ι * ((1 + B₀ ω + c₀ ω) ^ deg * W_fac w ^ deg) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (C_G * A_m ^ Fintype.card ι * (1 + B₀ ω + c₀ ω) ^ deg) * W_fac w ^ deg := by ring
    calc |J ω| ≤ ∫ w, |∫ σ : ι → E × ℝ, G w σ ∂(Measure.pi fun _ : ι => ν ω w)| ∂γ_sh :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w, (C_G * A_m ^ Fintype.card ι * (1 + B₀ ω + c₀ ω) ^ deg) * W_fac w ^ deg ∂γ_sh :=
          integral_mono h_int_w.abs (hWfac_int.const_mul _) h_pt_w
      _ = C_G * (A_m ^ Fintype.card ι * I_W) * (1 + B₀ ω + c₀ ω) ^ deg := by
          rw [integral_const_mul]; dsimp only [I_W]; ring
  have hJ_int : Integrable J P₀ :=
    ((hmom deg).const_mul (C_G * (A_m ^ Fintype.card ι * I_W))).mono'
      hJm.aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hJ_pt ω)
  exact ⟨hJm, hJ_pt, hJ_int⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Centered linear forms with polynomially bounded coefficients have a polynomially bounded
covariance. -/
theorem abs_dotProduct_sub_dotProduct_le_of_abs_le_pow [Fintype K] {X : E → K → ℝ}
    {Y : K → ℝ} {L_X : ℝ} {n_X : ℕ}
    (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X) (c_ξ : ℝ) (x y : E) :
    |X x ⬝ᵥ X y - Y ⬝ᵥ Y| ≤
      ((∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c_ξ ^ 2) *
        (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X := by
  set C_Y : ℝ := ∑ k : K, Y k ^ 2
  set C_cov_bd : ℝ := (∑ _k : K, |L_X| ^ 2) + C_Y + c_ξ ^ 2
  have hdotX : |X x ⬝ᵥ X y| ≤ (∑ _k : K, |L_X| ^ 2) * (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X := by
    calc |X x ⬝ᵥ X y| ≤ ∑ k : K, |X x k| * |X y k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ _k : K, (|L_X| * (1 + ‖x‖) ^ n_X) * (|L_X| * (1 + ‖y‖) ^ n_X) :=
          Finset.sum_le_sum fun k _ => mul_le_mul
            ((hXb k x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
            ((hXb k y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
            (abs_nonneg _) (by positivity)
      _ = (∑ _k : K, |L_X| ^ 2) * (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  have hdotY : |Y ⬝ᵥ Y| ≤ C_Y * (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X := by
    have hYY : Y ⬝ᵥ Y = C_Y := by
      dsimp only [dotProduct, C_Y]; exact Finset.sum_congr rfl fun _ _ => (sq _).symm
    have hY0 : 0 ≤ C_Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hYY, abs_of_nonneg hY0]
    have hx1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ n_X := one_le_pow₀ (by linarith [norm_nonneg x])
    have hy1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ n_X := one_le_pow₀ (by linarith [norm_nonneg y])
    calc C_Y = C_Y * 1 * 1 := by ring
      _ ≤ C_Y * (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx1 hY0) hy1 zero_le_one (by positivity)
  refine (abs_sub _ _).trans ((add_le_add hdotX hdotY).trans ?_)
  have hxy_nn : 0 ≤ (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X := by positivity
  have hsub : (∑ _k : K, |L_X| ^ 2) + C_Y ≤ C_cov_bd := by
    dsimp only [C_cov_bd]; linarith [sq_nonneg c_ξ]
  calc _ = ((∑ _k : K, |L_X| ^ 2) + C_Y) * ((1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X) := by ring
    _ ≤ C_cov_bd * ((1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X) :=
        mul_le_mul_of_nonneg_right hsub hxy_nn
    _ = C_cov_bd * (1 + ‖x‖) ^ n_X * (1 + ‖y‖) ^ n_X := by ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The covariance of two replicas in terms of the norms of all replicas. -/
private theorem abs_covariance_le_mul_prod [Fintype K] {ι : Type*} [Fintype ι] {X : E → K → ℝ}
    {Y : K → ℝ} {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X) (c_ξ : ℝ)
    (σ : ι → E × ℝ) (a b : ι) :
    |X (σ a).1 ⬝ᵥ X (σ b).1 - Y ⬝ᵥ Y| ≤
      ((∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c_ξ ^ 2) *
        ∏ o, (1 + ‖σ o‖) ^ (2 * n_X) := by
  have h (o : ι) : |(1 + ‖(σ o).1‖) ^ n_X| ≤ 1 * ∏ o, (1 + ‖σ o‖) ^ n_X := by
    rw [one_mul, abs_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ o)) 1) _).trans
      (one_add_norm_pow_le_prod σ n_X o)
  have h2 := (le_abs_self _).trans (abs_mul_le_mul_prod_one_add_norm_pow (h a) (h b))
  rw [one_mul, one_mul, ← two_mul] at h2
  refine (abs_dotProduct_sub_dotProduct_le_of_abs_le_pow hXb c_ξ _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The variance of one replica in terms of the norms of all replicas. -/
private theorem abs_variance_le_mul_prod [Fintype K] {ι : Type*} [Fintype ι] {X : E → K → ℝ}
    {Y : K → ℝ} {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X) (c_ξ : ℝ)
    (σ : ι → E × ℝ) (a : ι) :
    |X (σ a).1 ⬝ᵥ X (σ a).1 - (Y ⬝ᵥ Y + c_ξ ^ 2)| ≤
      ((∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c_ξ ^ 2) *
        ∏ o, (1 + ‖σ o‖) ^ (2 * n_X) := by
  have h1 : (1 : ℝ) ≤ ∏ o, (1 + ‖σ o‖) ^ (2 * n_X) :=
    Finset.one_le_prod₀ fun o _ => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  rw [← sub_sub]
  refine (abs_sub _ _).trans ((add_le_add (abs_covariance_le_mul_prod (Y := Y) hXb 0 σ a a)
    ((abs_of_nonneg (sq_nonneg c_ξ)).trans_le
      (le_mul_of_one_le_right (sq_nonneg _) h1))).trans_eq ?_)
  ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An observable times a covariance times a bounded factor grows polynomially. -/
private theorem abs_mul_mul_le_mul_prod {ι : Type*} [Fintype ι] {σ : ι → E × ℝ}
    {F C P a b c : ℝ} {m n : ℕ} (hF : |F| ≤ a * ∏ o, (1 + ‖σ o‖) ^ m)
    (hC : |C| ≤ b * ∏ o, (1 + ‖σ o‖) ^ n) (hP : |P| ≤ c) :
    |F * C * P| ≤ a * b * c * ∏ o, (1 + ‖σ o‖) ^ (m + n) :=
  (abs_mul_le_mul_of_abs_le (abs_mul_le_mul_prod_one_add_norm_pow hF hC) hP).trans_eq (by ring)

/-- The integral of the combination of the six covariance groups. -/
private theorem integral_half_mul_covariance_groups [Fintype R] [DecidableEq R] {Ω : Type*}
    [MeasurableSpace Ω] {P₀ : Measure Ω} {D F F' : R → Ω → ℝ} {O : R → R → Ω → ℝ}
    {D' Q : Ω → ℝ} (hD : ∀ i, Integrable (D i) P₀)
    (hO : ∀ i, ∀ j ∈ Finset.univ.erase i, Integrable (O i j) P₀) (hF : ∀ i, Integrable (F i) P₀)
    (hD' : Integrable D' P₀) (hF' : ∀ j, Integrable (F' j) P₀) (hQ : Integrable Q P₀) (n : ℝ) :
    ∫ ω, 1 / 2 * (∑ i, D i ω + ∑ i, ∑ j ∈ Finset.univ.erase i, O i j ω -
        n * ∑ i, F i ω - n * D' ω - n * ∑ j, F' j ω + n * (n + 1) * Q ω) ∂P₀ =
      1 / 2 * (∑ i, ∫ ω, D i ω ∂P₀ + ∑ i, ∑ j ∈ Finset.univ.erase i, ∫ ω, O i j ω ∂P₀ -
        n * ∑ i, ∫ ω, F i ω ∂P₀ - n * ∫ ω, D' ω ∂P₀ - n * ∑ j, ∫ ω, F' j ω ∂P₀ +
        n * (n + 1) * ∫ ω, Q ω ∂P₀) := by
  have i1 := integrable_finsetSum Finset.univ fun i _ => hD i
  have i2' (i : R) := integrable_finsetSum (Finset.univ.erase i) (hO i)
  have i2 := integrable_finsetSum Finset.univ fun i _ => i2' i
  have i3 := (integrable_finsetSum Finset.univ fun i _ => hF i).const_mul n
  have i4 := hD'.const_mul n
  have i5 := (integrable_finsetSum Finset.univ fun i _ => hF' i).const_mul n
  rw [integral_const_mul]
  refine congrArg _ ((integral_add ((((i1.add i2).sub i3).sub i4).sub i5) (hQ.const_mul _)).trans
    (congrArg₂ _ ((integral_sub (((i1.add i2).sub i3).sub i4) i5).trans (congrArg₂ _
      ((integral_sub ((i1.add i2).sub i3) i4).trans (congrArg₂ _ ((integral_sub (i1.add i2)
        i3).trans (congrArg₂ _ ((integral_add i1 i2).trans (congrArg₂ _
          (integral_finsetSum _ fun i _ => hD i) ((integral_finsetSum _ fun i _ => i2' i).trans
            (Finset.sum_congr rfl fun i _ => integral_finsetSum _ (hO i)))))
        ((integral_const_mul ..).trans (congrArg _ (integral_finsetSum _ fun i _ => hF i)))))
      (integral_const_mul ..)))
      ((integral_const_mul ..).trans (congrArg _ (integral_finsetSum _ fun i _ => hF' i)))))
    (integral_const_mul ..)))

/-- **Disorder-averaged `v ∈ (0, 1)` derivative and Gaussian integration by parts** for a confined
extended replica Gibbs state over an arbitrary old-disorder space `(Ω, P₀)`. Suppose `E₀ ω` is
jointly measurable with confinement `E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖²` and unit-ball lower bound
`-c₀ ω ≤ E₀ ω x`, where `1 + B₀ + c₀ ∈ L^k(P₀)` for every `k : ℕ`. Then the quenched average
`v ↦ ∫ ω, ∫ w, ⟨f(σ.1) ∏_r ψ_r(S_v(w, σ_r))⟩ ∂γ_sh ∂P₀` is differentiable at `v₀ ∈ (0, 1)`, all
six covariance groups are `P₀`-integrable, and its derivative is `(1 / 2)` times their `P₀`-average.
This is the model-free engine for Talagrand's Lemma 3.2.8 and Theorem 3.2.14. -/
theorem hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [Fintype K] [Fintype R] [DecidableEq R]
    {κ : ℝ} (hκ : 0 < κ)
    {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    (hu0 : ∀ x, u x ≤ 0) {D₁ D₂ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let ν (v : ℝ) (ω : Ω) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ ω p.1 + u (S v w p))
    let C_off (x y : E) : ℝ := X x ⬝ᵥ X y - Y ⬝ᵥ Y
    let C_diag (x : E) : ℝ := X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c_ξ ^ 2)
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    let ψ_dd (r : R) (x : ℝ) : ℝ :=
      deriv (deriv (ψ r)) x + 2 * deriv (ψ r) x * deriv u x +
        ψ r x * deriv (deriv u) x + ψ r x * deriv u x ^ 2
    let I_diag1 (i : R) (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * C_diag (σ i).1 *
          (ψ_dd i (S v₀ w (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S v₀ w (σ r)))
        ∂(Measure.pi fun _ : R => ν v₀ ω w) ∂γ_sh
    let I_off1 (i j : R) (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * C_off (σ i).1 (σ j).1 *
          (ψ_d i (S v₀ w (σ i)) * ψ_d j (S v₀ w (σ j)) *
            ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S v₀ w (σ r)))
        ∂(Measure.pi fun _ : R => ν v₀ ω w) ∂γ_sh
    let I_off2 (i : R) (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : Option R → E × ℝ,
        f (fun r => (σ (some r)).1) * C_off (σ (some i)).1 (σ none).1 *
          (ψ_d i (S v₀ w (σ (some i))) *
            ∏ r ∈ Finset.univ.erase i, ψ r (S v₀ w (σ (some r)))) *
          deriv u (S v₀ w (σ none))
        ∂(Measure.pi fun _ : Option R => ν v₀ ω w) ∂γ_sh
    let I_diag2 (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : Option R → E × ℝ,
        f (fun r => (σ (some r)).1) * C_diag (σ none).1 *
          (∏ r, ψ r (S v₀ w (σ (some r)))) *
          (deriv (deriv u) (S v₀ w (σ none)) + deriv u (S v₀ w (σ none)) ^ 2)
        ∂(Measure.pi fun _ : Option R => ν v₀ ω w) ∂γ_sh
    let I_off3 (j : R) (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : Option R → E × ℝ,
        f (fun r => (σ (some r)).1) * C_off (σ none).1 (σ (some j)).1 *
          (ψ_d j (S v₀ w (σ (some j))) *
            ∏ r ∈ Finset.univ.erase j, ψ r (S v₀ w (σ (some r)))) *
          deriv u (S v₀ w (σ none))
        ∂(Measure.pi fun _ : Option R => ν v₀ ω w) ∂γ_sh
    let I_off4 (ω : Ω) : ℝ :=
      ∫ w, ∫ σ : Option (Option R) → E × ℝ,
        f (fun r => (σ (some (some r))).1) * C_off (σ none).1 (σ (some none)).1 *
          (∏ r, ψ r (S v₀ w (σ (some (some r))))) *
          deriv u (S v₀ w (σ none)) * deriv u (S v₀ w (σ (some none)))
        ∂(Measure.pi fun _ : Option (Option R) => ν v₀ ω w) ∂γ_sh
    (∀ i : R, Integrable (I_diag1 i) P₀) ∧
      (∀ i : R, ∀ j ∈ Finset.univ.erase i, Integrable (I_off1 i j) P₀) ∧
      (∀ i : R, Integrable (I_off2 i) P₀) ∧
      Integrable I_diag2 P₀ ∧
      (∀ j : R, Integrable (I_off3 j) P₀) ∧
      Integrable I_off4 P₀ ∧
      HasDerivAt
        (fun v => ∫ ω, ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r))
          ∂(Measure.pi fun _ : R => ν v ω w) ∂γ_sh ∂P₀)
        ((1 / 2) * (
          (∑ i : R, ∫ ω, I_diag1 i ω ∂P₀) +
          (∑ i : R, ∑ j ∈ Finset.univ.erase i, ∫ ω, I_off1 i j ω ∂P₀) -
          (Fintype.card R : ℝ) * ∑ i : R, ∫ ω, I_off2 i ω ∂P₀ -
          (Fintype.card R : ℝ) * ∫ ω, I_diag2 ω ∂P₀ -
          (Fintype.card R : ℝ) * ∑ j : R, ∫ ω, I_off3 j ω ∂P₀ +
          (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) * ∫ ω, I_off4 ω ∂P₀))
        v₀ := by
  intro γ_sh S ν C_off C_diag ψ_d ψ_dd I_diag1 I_off1 I_off2 I_diag2 I_off3 I_off4
  have hc₀ : ∀ ω, 0 ≤ c₀ ω := fun ω =>
    nonneg_of_confining_of_neg_le (hE₀_conf ω) (hE₀_low ω)
  have : IsFiniteMeasure P₀ :=
    (integrable_const_iff.1 (by simpa using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)).resolve_left
      one_ne_zero
  obtain ⟨B, hB1, hψB, -, hu'B, -, hψdB, hψddB, hu2B⟩ :=
    exists_one_le_abs_tiltedDeriv_le hM₀ hM₁ hM₂ hD₁ hD₂
  set C_cov : ℝ := (∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c_ξ ^ 2
  have hC_cov : 0 ≤ C_cov := by positivity
  set M : ℝ := |C_f| * C_cov * B ^ (Fintype.card R + 2)
  have hM : 0 ≤ M := by positivity
  -- Bounds: an observable, a covariance, and at most `card R + 2` factors bounded by `B`
  have hf1 : ∀ σ : R → E × ℝ, |f fun r => (σ r).1| ≤ |C_f| * ∏ r, (1 + ‖σ r‖) ^ m_f :=
    abs_comp_le_prod_of_injective hfb norm_fst_le Function.injective_id
  have hP (s : Finset R) (x : R → ℝ) {a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
      |a * b * ∏ r ∈ s, ψ r (x r)| ≤ B ^ (Fintype.card R + 2) :=
    (abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le ha hb)
      ((s.abs_prod_le_pow_card fun r _ => hψB r (x r)).trans
        (pow_le_pow_right₀ hB1 s.card_le_univ))).trans_eq (by ring)
  have h1B : |(1 : ℝ)| ≤ B := by rwa [abs_one]
  -- Measurability of the factors
  have hum' : Measurable (deriv u) := measurable_deriv u
  have hum'' : Measurable (deriv (deriv u)) := measurable_deriv _
  have hψm (r) : Measurable (ψ r) := (hψd r).continuous.measurable
  have hψm' (r) : Measurable (deriv (ψ r)) := measurable_deriv _
  have hψm'' (r) : Measurable (deriv (deriv (ψ r))) := measurable_deriv _
  obtain ⟨C_R, hC_R, hctrlR⟩ :=
    measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal (ι := R) μ P₀ hκ hB₀ hc₀ hmom
      hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ (m_f + 2 * n_X)
  obtain ⟨C_O, hC_O, hctrlO⟩ :=
    measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal (ι := Option R) μ P₀ hκ hB₀ hc₀
      hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ (m_f + 2 * n_X)
  obtain ⟨C_OO, hC_OO, hctrlOO⟩ :=
    measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal (ι := Option (Option R)) μ P₀ hκ
      hB₀ hc₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ (m_f + 2 * n_X)
  have hf2 (σ : Option R → E × ℝ) := abs_comp_some_le_prod hf1 σ
  have hf3 (σ : Option (Option R) → E × ℝ) := abs_comp_some_le_prod hf2 σ
  have g1 (i : R) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlR hv.1 hv.2
    (G := fun w σ => f (fun r => (σ r).1) * C_diag (σ i).1 *
      (ψ_dd i (S v w (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S v w (σ r))))
    (by fun_prop [dotProduct]) hM fun w σ => (congrArg abs (by ring)).trans_le
      (abs_mul_mul_le_mul_prod (hf1 σ) (abs_variance_le_mul_prod hXb c_ξ σ i)
        (hP _ (fun r => S v w (σ r)) (hψddB i _) h1B))
  have g2 (i j : R) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlR hv.1 hv.2
    (G := fun w σ => f (fun r => (σ r).1) * C_off (σ i).1 (σ j).1 *
      (ψ_d i (S v w (σ i)) * ψ_d j (S v w (σ j)) *
        ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S v w (σ r))))
    (by fun_prop [dotProduct]) hM fun w σ =>
      abs_mul_mul_le_mul_prod (hf1 σ) (abs_covariance_le_mul_prod hXb c_ξ σ i j)
        (hP _ (fun r => S v w (σ r)) (hψdB i _) (hψdB j _))
  have g3 (i : R) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlO hv.1 hv.2
    (G := fun w σ => f (fun r => (σ (some r)).1) * C_off (σ (some i)).1 (σ none).1 *
      (ψ_d i (S v w (σ (some i))) * ∏ r ∈ Finset.univ.erase i, ψ r (S v w (σ (some r)))) *
      deriv u (S v w (σ none)))
    (by fun_prop [dotProduct]) hM fun w σ => (congrArg abs (by beta_reduce; ring)).trans_le
      (abs_mul_mul_le_mul_prod (hf2 σ) (abs_covariance_le_mul_prod hXb c_ξ σ (some i) none)
        (hP _ (fun r => S v w (σ (some r))) (hψdB i (S v w (σ (some i))))
          (hu'B (S v w (σ none)))))
  have g4 {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlO hv.1 hv.2
    (G := fun w σ => f (fun r => (σ (some r)).1) * C_diag (σ none).1 *
      (∏ r, ψ r (S v w (σ (some r)))) *
      (deriv (deriv u) (S v w (σ none)) + deriv u (S v w (σ none)) ^ 2))
    (by fun_prop [dotProduct]) hM fun w σ => (congrArg abs (by beta_reduce; ring)).trans_le
      (abs_mul_mul_le_mul_prod (hf2 σ) (abs_variance_le_mul_prod hXb c_ξ σ none)
        (hP _ (fun r => S v w (σ (some r))) (hu2B _) h1B))
  have g5 (j : R) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlO hv.1 hv.2
    (G := fun w σ => f (fun r => (σ (some r)).1) * C_off (σ none).1 (σ (some j)).1 *
      (ψ_d j (S v w (σ (some j))) * ∏ r ∈ Finset.univ.erase j, ψ r (S v w (σ (some r)))) *
      deriv u (S v w (σ none)))
    (by fun_prop [dotProduct]) hM fun w σ => (congrArg abs (by beta_reduce; ring)).trans_le
      (abs_mul_mul_le_mul_prod (hf2 σ) (abs_covariance_le_mul_prod hXb c_ξ σ none (some j))
        (hP _ (fun r => S v w (σ (some r))) (hψdB j (S v w (σ (some j))))
          (hu'B (S v w (σ none)))))
  have g6 {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := hctrlOO hv.1 hv.2
    (G := fun w σ => f (fun r => (σ (some (some r))).1) * C_off (σ none).1 (σ (some none)).1 *
      (∏ r, ψ r (S v w (σ (some (some r))))) *
      deriv u (S v w (σ none)) * deriv u (S v w (σ (some none))))
    (by fun_prop [dotProduct]) hM fun w σ => (congrArg abs (by beta_reduce; ring)).trans_le
      (abs_mul_mul_le_mul_prod (hf3 σ) (abs_covariance_le_mul_prod hXb c_ξ σ none (some none))
        (hP _ (fun r => S v w (σ (some (some r)))) (hu'B (S v w (σ none)))
          (hu'B (S v w (σ (some none))))))
  have hv₀' := Ioo_subset_Icc_self hv₀
  refine ⟨fun i => (g1 i hv₀').2.2, fun i j _ => (g2 i j hv₀').2.2, fun i => (g3 i hv₀').2.2,
    (g4 hv₀').2.2, fun j => (g5 j hv₀').2.2, (g6 hv₀').2.2, ?_⟩
  -- A common integrable majorant of the derivative
  have hbig {J : ℝ → Ω → ℝ} {C : ℝ} {n : ℕ} (hC : 0 ≤ C) (hn : n ≤ Fintype.card R + 2)
      (h : ∀ v ∈ Icc (0 : ℝ) 1, ∀ ω, |J v ω| ≤ C * (1 + B₀ ω + c₀ ω) ^ ((m_f + 2 * n_X) * n)) :
      (fun p : ℝ × Ω => J p.1 p.2) =O[𝓟 (Ioo 0 1 ×ˢ univ)] fun p : ℝ × Ω =>
        (1 + B₀ p.2 + c₀ p.2) ^ ((m_f + 2 * n_X) * (Fintype.card R + 2)) := by
    refine Asymptotics.isBigO_principal.2 ⟨C, fun p hp =>
      (h p.1 (Ioo_subset_Icc_self hp.1) p.2).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact (pow_le_pow_right₀ (by linarith [hB₀ p.2, hc₀ p.2]) (Nat.mul_le_mul_left _ hn)).trans
      (le_abs_self _)
  have hR : Fintype.card R ≤ Fintype.card R + 2 := Nat.le_add_right _ _
  have hO : Fintype.card (Option R) ≤ Fintype.card R + 2 := by simp
  have hOO : Fintype.card (Option (Option R)) ≤ Fintype.card R + 2 := by simp
  have b1 (i) := hbig (mul_nonneg hM hC_R) hR fun v hv => (g1 i hv).2.1
  have b2 (i j) := hbig (mul_nonneg hM hC_R) hR fun v hv => (g2 i j hv).2.1
  have b3 (i) := hbig (mul_nonneg hM hC_O) hO fun v hv => (g3 i hv).2.1
  have b4 := hbig (mul_nonneg hM hC_O) hO fun v hv => (g4 hv).2.1
  have b5 (j) := hbig (mul_nonneg hM hC_O) hO fun v hv => (g5 j hv).2.1
  have b6 := hbig (mul_nonneg hM hC_OO) hOO fun v hv => (g6 hv).2.1
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_principal.1
    (((((((Asymptotics.IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) => b1 i).add
      (Asymptotics.IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) =>
        Asymptotics.IsBigO.fun_sum fun j (_ : j ∈ Finset.univ.erase i) => b2 i j)).sub
      ((Asymptotics.IsBigO.fun_sum fun i (_ : i ∈ Finset.univ) => b3 i).const_mul_left
        (Fintype.card R : ℝ))).sub (b4.const_mul_left (Fintype.card R : ℝ))).sub
      ((Asymptotics.IsBigO.fun_sum fun j (_ : j ∈ Finset.univ) => b5 j).const_mul_left
        (Fintype.card R : ℝ))).add
      (b6.const_mul_left ((Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1)))).const_mul_left
      (1 / 2 : ℝ))
  obtain ⟨_, -, hctrlF⟩ :=
    measurable_and_abs_le_integral_w_pi_tilted_prod_gaussianReal (ι := R) μ P₀ hκ hB₀ hc₀ hmom
      hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ m_f
  have hFi {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) := (hctrlF hv.1 hv.2
    (G := fun w σ => f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r)))
    (by fun_prop [dotProduct]) (C_G := |C_f| * B ^ Fintype.card R) (by positivity) fun w σ =>
      (abs_mul_le_mul_of_abs_le (hf1 σ) <|
        Finset.univ.abs_prod_le_pow_card fun r _ => hψB r _).trans_eq
          (by rw [Finset.card_univ]; ring)).2.2
  have hlin := integral_half_mul_covariance_groups (fun i => (g1 i hv₀').2.2)
    (fun i j _ => (g2 i j hv₀').2.2) (fun i => (g3 i hv₀').2.2) (g4 hv₀').2.2
    (fun j => (g5 j hv₀').2.2) (g6 hv₀').2.2 (Fintype.card R : ℝ)
  have hDi := ((((((integrable_finsetSum Finset.univ fun i _ => (g1 i hv₀').2.2).add
    (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum (Finset.univ.erase i) fun j _ => (g2 i j hv₀').2.2)).sub
    ((integrable_finsetSum Finset.univ fun i _ => (g3 i hv₀').2.2).const_mul
      (Fintype.card R : ℝ))).sub ((g4 hv₀').2.2.const_mul (Fintype.card R : ℝ))).sub
    ((integrable_finsetSum Finset.univ fun j _ => (g5 j hv₀').2.2).const_mul
      (Fintype.card R : ℝ))).add
    ((g6 hv₀').2.2.const_mul ((Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1)))).const_mul
    (1 / 2 : ℝ)
  have hnhds := Ioo_mem_nhds hv₀.1 hv₀.2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (eventually_of_mem hnhds fun v hv => (hFi (Ioo_subset_Icc_self hv)).aestronglyMeasurable)
    (hFi hv₀') hDi.aestronglyMeasurable
    (ae_of_all _ fun ω v hv => hc (v, ω) ⟨hv, mem_univ _⟩) ((hmom _).norm.const_mul c)
    (ae_of_all _ fun ω v hv => hasDerivAt_integral_pi_tilted_prod_gaussianReal_sqrt μ hκ (hB₀ ω)
      (hE₀m.comp measurable_prodMk_left) (hE₀_conf ω) (hE₀_low ω) X Y hXm hXb horth c_ξ hu hu₂
      hu0 hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv)).2.congr_deriv hlin

end ConfinedExtended

end MeasureTheory

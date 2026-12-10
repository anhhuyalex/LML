/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFieldMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyEndpoints
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import LeanMachineLearning.ForMathlib.Order.Interval.UnitIoo

/-!
# Section 5.5: the `q`-derivative of the pressure `p*_{N,M}` (5.101)

For the V-statistics energy `V = pairFieldEnergy c u` and the interpolating pressure
`p*_{N,M}(q) = c E log E_ξ exp V(√q z + √(1-q) ξ)` of (5.89), this file proves the `q`-derivative
formula (5.101): Gaussian integration by parts in `z_k` and in `ξ_k` turns `dp*/dq` into minus
one half of the average of the two-replica pair product, the replicas sharing `z`.

## Main declarations

* `SpinGlasses.decoupledPairProduct`: the integrand of (5.101), with two replicas sharing `z`.
* `SpinGlasses.hasDerivAt_pStar_q`: (5.101), `∂_q p*_{N,M}(q) = -(1/2) 𝔼⟨pair product⟩`.
* `SpinGlasses.hasDerivAt_integral_log_integral_exp_field_q_eq_neg_half`: the same for a
  general smooth field energy, `-(1/2) ∑_k E ⟨∂_kV⟩²`.
* `SpinGlasses.continuous_pStar_q`, `SpinGlasses.continuousOn_pStar_q`: continuity in `q`.

**Book correction.** (5.101) as printed omits the replica superscripts: the two factors of the
pair product are evaluated at two replicas that share `z`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset Set Filter
open scoped NNReal Topology SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

local notation "γ" => gaussianReal 0 1

section FieldPath

variable {M : ℕ} {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}

/-- The path derivative `∂_q V(√q z + √(1-q) ξ)`. -/
theorem hasDerivAt_field_path (hV : SmartPathFieldPotential V V' V'' B D D₂) (z ξ : Fin M → ℝ)
    {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    HasDerivAt (fun s : ℝ => V (fun k => √s * z k + √(1 - s) * ξ k))
      (∑ k, V' k (fun j => √r * z j + √(1 - r) * ξ j) *
        (z k / (2 * √r) - ξ k / (2 * √(1 - r)))) r := by
  have hθ : HasDerivAt (fun s : ℝ => fun k : Fin M => √s * z k + √(1 - s) * ξ k)
      (fun k => z k / (2 * √r) - ξ k / (2 * √(1 - r))) r :=
    hasDerivAt_pi.2 fun k => by
      simpa only [mul_comm] using hasDerivAt_sqrt_mul_add_sqrt_one_sub_mul hr0 hr1 (z k) (ξ k)
  have h := (hV.hasFDerivAt (fun j => √r * z j + √(1 - r) * ξ j)).comp_hasDerivAt r hθ
  refine h.congr_deriv ?_
  simp

/-- The derivative of the log normalizer along the path, as a tilted average. -/
theorem hasDerivAt_log_integral_exp_field_path (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (z : Fin M → ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => Real.log (∫ ξ, Real.exp (V (fun k => √s * z k + √(1 - s) * ξ k))
        ∂(Measure.pi fun _ : Fin M => γ)))
      (∫ ξ, ∑ k, V' k (fun j => √q * z j + √(1 - q) * ξ j) *
        (z k / (2 * √q) - ξ k / (2 * √(1 - q)))
        ∂((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun k => √q * z k + √(1 - q) * ξ k))) q := by
  obtain ⟨δ, hδ, hδ_bd⟩ := exists_Ioo_nhds_bound hq
  have hVm := hV.measurable
  have hθm (s : ℝ) :
      Measurable fun ξ : Fin M → ℝ => fun k : Fin M => √s * z k + √(1 - s) * ξ k := by
    fun_prop
  have hEm (s : ℝ) : Measurable fun ξ : Fin M → ℝ => V (fun k => √s * z k + √(1 - s) * ξ k) :=
    hVm.comp (hθm s)
  have hE'm (s : ℝ) : Measurable fun ξ : Fin M → ℝ =>
      ∑ k, V' k (fun j => √s * z j + √(1 - s) * ξ j) *
        (z k / (2 * √s) - ξ k / (2 * √(1 - s))) :=
    Finset.measurable_sum _ fun k _ => ((hV.measurable_partial k).comp (hθm s)).mul
      (measurable_const.sub ((measurable_pi_apply k).div_const _))
  have hξi (k : Fin M) : Integrable (fun ξ : Fin M → ℝ => |ξ k|) (Measure.pi fun _ : Fin M => γ) :=
    (integrable_comp_eval (μ := fun _ : Fin M => γ) (i := k) IsGaussian.integrable_id).abs
  refine hasDerivAt_log_integral_exp_of_dominated (μ := Measure.pi fun _ : Fin M => γ)
    (E := fun s ξ => V (fun k => √s * z k + √(1 - s) * ξ k))
    (E' := fun s ξ => ∑ k, V' k (fun j => √s * z j + √(1 - s) * ξ j) *
        (z k / (2 * √s) - ξ k / (2 * √(1 - s))))
    (s := Ioo (q - δ) (q + δ)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (Real.measurable_exp.comp (hEm s)).aestronglyMeasurable)
    (integrable_exp_of_ae_le (hEm q).aemeasurable (ae_of_all _ fun _ => hV.le _))
    ((hE'm q).mul (Real.measurable_exp.comp (hEm q))).aestronglyMeasurable
    (b := fun ξ => (D * ∑ k, (|z k| + |ξ k|) / (2 * √δ)) * Real.exp B)
    ((((integrable_finsetSum _ fun k _ =>
      ((integrable_const |z k|).add (hξi k)).div_const _)).const_mul D).mul_const _) ?_ ?_
  · refine ae_of_all _ fun ξ r hr => abs_mul_exp_le ?_ (hV.le _)
    obtain ⟨h1, h2⟩ := hδ_bd r hr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hV.abs_partial_le _ _) (abs_div_two_sqrt_sub_le hδ h1 h2) (abs_nonneg _)
      (hV.D_nonneg k)
  · refine ae_of_all _ fun ξ r hr => ?_
    obtain ⟨h1, h2⟩ := hδ_bd r hr
    exact hasDerivAt_field_path hV z ξ (hδ.trans_le h1).ne' (by linarith : r < 1).ne

/-- **The `q`-derivative of the quenched pressure of a field energy `V(√q z + √(1-q) ξ)`.**
Differentiation under the integral sign: the derivative is the Gibbs average of the path
derivative `∑_k ∂_kV(θ)(z_k/(2√q) - ξ_k/(2√(1-q)))`. -/
theorem hasDerivAt_integral_log_integral_exp_field_q
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q' : ℝ => ∫ z, Real.log (∫ ξ, Real.exp
        (V (fun k => √q' * z k + √(1 - q') * ξ k)) ∂(Measure.pi fun _ : Fin M => γ))
        ∂(Measure.pi fun _ : Fin M => γ))
      (∫ z, ∫ ξ, ∑ k, V' k (fun j => √q * z j + √(1 - q) * ξ j) *
        (z k / (2 * √q) - ξ k / (2 * √(1 - q)))
        ∂((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun k => √q * z k + √(1 - q) * ξ k)) ∂(Measure.pi fun _ : Fin M => γ)) q := by
  let P := Measure.pi fun _ : Fin M => γ
  obtain ⟨δ, hδ, hδ_bd⟩ := exists_Ioo_nhds_bound hq
  have hVm := hV.measurable
  have hθm (s : ℝ) : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      fun k : Fin M => √s * p.1 k + √(1 - s) * p.2 k := by fun_prop
  have hEm (s : ℝ) : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      V (fun k => √s * p.1 k + √(1 - s) * p.2 k) := hVm.comp (hθm s)
  have hE'm (s : ℝ) : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      ∑ k, V' k (fun j => √s * p.1 j + √(1 - s) * p.2 j) *
        (p.1 k / (2 * √s) - p.2 k / (2 * √(1 - s))) :=
    Finset.measurable_sum _ fun k _ => ((hV.measurable_partial k).comp (hθm s)).mul
      ((((measurable_pi_apply k).comp measurable_fst).div_const _).sub
        (((measurable_pi_apply k).comp measurable_snd).div_const _))
  have hFm (s : ℝ) : Measurable fun z : Fin M → ℝ =>
      Real.log (∫ ξ, Real.exp (V (fun k => √s * z k + √(1 - s) * ξ k)) ∂P) :=
    Real.measurable_log.comp
      (Real.measurable_exp.comp (hEm s)).stronglyMeasurable.integral_prod_right'.measurable
  have hFi (s : ℝ) : Integrable (fun z : Fin M → ℝ =>
      Real.log (∫ ξ, Real.exp (V (fun k => √s * z k + √(1 - s) * ξ k)) ∂P)) P :=
    integrable_of_measurable_bound (hFm s) fun z => abs_log_integral_exp_le_of_ae_abs_le
      ((hEm s).comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun ξ => hV.abs_le _)
  have hL'm (s : ℝ) : Measurable fun z : Fin M → ℝ =>
      ∫ ξ, ∑ k, V' k (fun j => √s * z j + √(1 - s) * ξ j) *
        (z k / (2 * √s) - ξ k / (2 * √(1 - s)))
        ∂(P.tilted fun ξ => V (fun k => √s * z k + √(1 - s) * ξ k)) :=
    measurable_integral_tilted_dep (μ := P) (hEm s) (hE'm s)
  let m := ∫ x : ℝ, |x| ∂γ
  let dom (z : Fin M → ℝ) : ℝ := D / (2 * √δ) * ∑ k, (|z k| + Real.exp (2 * B) * m)
  have hdom_i : Integrable dom P := by
    refine Integrable.const_mul (integrable_finsetSum _ fun k _ => ?_) _
    exact ((integrable_comp_eval (μ := fun _ : Fin M => γ) (i := k)
      IsGaussian.integrable_id).abs).add (integrable_const _)
  have hbound (z : Fin M → ℝ) {t : ℝ} (ht : t ∈ Ioo (q - δ) (q + δ)) :
      |∫ ξ, ∑ k, V' k (fun j => √t * z j + √(1 - t) * ξ j) *
        (z k / (2 * √t) - ξ k / (2 * √(1 - t))) ∂(P.tilted fun ξ =>
          V (fun k => √t * z k + √(1 - t) * ξ k))| ≤ dom z := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [dom]
    have hD : 0 ≤ D := hV.D_nonneg ⟨0, hM⟩
    obtain ⟨h1, h2⟩ := hδ_bd t ht
    have hEt : Measurable fun ξ : Fin M → ℝ => V (fun k => √t * z k + √(1 - t) * ξ k) :=
      (hEm t).comp (measurable_const.prodMk measurable_id)
    have hξi (k : Fin M) : Integrable (fun ξ : Fin M → ℝ => |ξ k|) P :=
      (integrable_comp_eval (μ := fun _ : Fin M => γ) (i := k) IsGaussian.integrable_id).abs
    have hg_i : Integrable (fun ξ : Fin M → ℝ => D / (2 * √δ) *
        ∑ k, (|z k| + |ξ k|)) P :=
      (integrable_finsetSum _ fun k _ => (integrable_const _).add (hξi k)).const_mul _
    have hpt (ξ : Fin M → ℝ) : |∑ k, V' k (fun j => √t * z j + √(1 - t) * ξ j) *
        (z k / (2 * √t) - ξ k / (2 * √(1 - t)))| ≤ D / (2 * √δ) * ∑ k, (|z k| + |ξ k|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      calc _ ≤ D * ((|z k| + |ξ k|) / (2 * √δ)) :=
            mul_le_mul (hV.abs_partial_le _ _) (abs_div_two_sqrt_sub_le hδ h1 h2) (abs_nonneg _)
              (hV.D_nonneg k)
        _ = _ := by ring
    have hf_m : Measurable fun ξ : Fin M → ℝ => ∑ k, V' k (fun j => √t * z j + √(1 - t) * ξ j) *
        (z k / (2 * √t) - ξ k / (2 * √(1 - t))) :=
      (hE'm t).comp (measurable_const.prodMk measurable_id)
    have hf_i : Integrable (fun ξ : Fin M → ℝ => ∑ k, V' k (fun j => √t * z j + √(1 - t) * ξ j) *
        (z k / (2 * √t) - ξ k / (2 * √(1 - t)))) (P.tilted fun ξ =>
          V (fun k => √t * z k + √(1 - t) * ξ k)) :=
      integrable_tilted_of_abs_le_envelope hEt.aemeasurable hf_m.aestronglyMeasurable hg_i
        (ae_of_all _ fun _ => hV.le _) (ae_of_all _ hpt)
    have hξi' (k : Fin M) : Integrable (fun ξ : Fin M → ℝ => |ξ k|) (P.tilted fun ξ =>
          V (fun k => √t * z k + √(1 - t) * ξ k)) :=
      integrable_tilted_of_abs_le_envelope hEt.aemeasurable
        ((measurable_pi_apply k).norm.aestronglyMeasurable) (hξi k) (ae_of_all _ fun _ => hV.le _)
        (ae_of_all _ fun _ => (abs_abs _).le)
    have hmom (k : Fin M) : ∫ ξ, |ξ k| ∂(P.tilted fun ξ =>
          V (fun k => √t * z k + √(1 - t) * ξ k)) ≤ Real.exp (2 * B) * m := by
      have h := abs_integral_tilted_le_exp_mul_integral_abs (μ := P) hEt.aemeasurable
        (C := B) (ae_of_all _ fun ξ => hV.abs_le _) (hξi k)
      have hm : ∫ ξ, |ξ k| ∂P = m := by
        exact (measurePreserving_eval (fun _ : Fin M => γ) k).integral_comp_of_aestronglyMeasurable
          (g := fun x : ℝ => |x|) (continuous_abs.measurable.aestronglyMeasurable)
      simpa only [probReal_univ, div_one, abs_abs, hm] using (le_abs_self _).trans h
    calc _ ≤ ∫ ξ, |∑ k, V' k (fun j => √t * z j + √(1 - t) * ξ j) *
            (z k / (2 * √t) - ξ k / (2 * √(1 - t)))| ∂(P.tilted fun ξ =>
              V (fun k => √t * z k + √(1 - t) * ξ k)) := abs_integral_le_integral_abs
      _ ≤ ∫ ξ, D / (2 * √δ) * ∑ k, (|z k| + |ξ k|) ∂(P.tilted fun ξ =>
              V (fun k => √t * z k + √(1 - t) * ξ k)) :=
        integral_mono hf_i.abs ((integrable_finsetSum _ fun k _ =>
          (integrable_const _).add (hξi' k)).const_mul _) hpt
      _ = D / (2 * √δ) * ∑ k, (|z k| + ∫ ξ, |ξ k| ∂(P.tilted fun ξ =>
              V (fun k => √t * z k + √(1 - t) * ξ k))) := by
        have hprob : IsProbabilityMeasure (P.tilted fun ξ =>
            V (fun k => √t * z k + √(1 - t) * ξ k)) :=
          isProbabilityMeasure_tilted_of_ae_le hEt.aemeasurable (ae_of_all _ fun _ => hV.le _)
        rw [integral_const_mul, integral_finsetSum (f := fun k (ξ : Fin M → ℝ) => |z k| + |ξ k|)
          _ fun k _ => (integrable_const (|z k|)).add (hξi' k)]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_add (integrable_const _) (hξi' k), integral_const, probReal_univ, one_smul]
      _ ≤ dom z := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
        exact add_le_add_right (hmom k) _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun s z => Real.log (∫ ξ, Real.exp (V (fun k => √s * z k + √(1 - s) * ξ k)) ∂P))
    (F' := fun s z => ∫ ξ, ∑ k, V' k (fun j => √s * z j + √(1 - s) * ξ j) *
        (z k / (2 * √s) - ξ k / (2 * √(1 - s)))
        ∂(P.tilted fun ξ => V (fun k => √s * z k + √(1 - s) * ξ k)))
    (s := Ioo (q - δ) (q + δ)) (x₀ := q) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (hFm s).aestronglyMeasurable) (hFi q)
    (hL'm q).aestronglyMeasurable
    (ae_of_all _ fun z t ht => by rw [Real.norm_eq_abs]; exact hbound z ht) hdom_i
    (ae_of_all _ fun z t ht => by
      obtain ⟨h1, h2⟩ := hδ_bd t ht
      exact hasDerivAt_log_integral_exp_field_path hV z ⟨hδ.trans_le h1, by linarith⟩)
  exact key.2

/-- Chain rule for a function with a partial derivative in the coordinate `k`, along the line in
which the coordinate `k` of `ξ` moves: the field `√q z + √(1-q) ξ` moves in `k` at speed
`√(1-q)`. -/
theorem hasDerivAt_comp_field_update_ξ {W W' : (Fin M → ℝ) → ℝ} {k : Fin M}
    (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r) (q : ℝ)
    (z ξ : Fin M → ℝ) (r : ℝ) :
    HasDerivAt (fun τ : ℝ => W (fun j => √q * z j + √(1 - q) * update ξ k τ j))
      (√(1 - q) * W' (fun j => √q * z j + √(1 - q) * update ξ k r j)) r := by
  have hfun (τ : ℝ) : (fun j => √q * z j + √(1 - q) * update ξ k τ j) =
      update (fun j => √q * z j + √(1 - q) * ξ j) k (√q * z k + √(1 - q) * τ) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [update_of_ne hj]
  simp only [hfun]
  exact hasDerivAt_comp_update_const_add_mul hW _ _ _ r

/-- The same along the line in which the coordinate `k` of `z` moves, at speed `√q`. -/
theorem hasDerivAt_comp_field_update_z {W W' : (Fin M → ℝ) → ℝ} {k : Fin M}
    (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r) (q : ℝ)
    (z ξ : Fin M → ℝ) (r : ℝ) :
    HasDerivAt (fun τ : ℝ => W (fun j => √q * update z k τ j + √(1 - q) * ξ j))
      (√q * W' (fun j => √q * update z k r j + √(1 - q) * ξ j)) r := by
  have hfun (τ : ℝ) : (fun j => √q * update z k τ j + √(1 - q) * ξ j) =
      update (fun j => √q * z j + √(1 - q) * ξ j) k (√(1 - q) * ξ k + √q * τ) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp [add_comm]
    · simp [update_of_ne hj]
  simp only [hfun]
  exact hasDerivAt_comp_update_const_add_mul hW _ _ _ r

/-- **Stein in `ξ_k` inside the Gibbs average:** for the tilted law `ν_z` of `ξ` with energy
`V(√q z + √(1-q) ξ)`, `⟨ξ_k ∂_kV⟩ = √(1-q) ⟨∂_k²V + (∂_kV)²⟩`. -/
theorem integral_mul_partial_tilted_field_ξ (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (q : ℝ) (z : Fin M → ℝ) (k : Fin M) :
    ∫ ξ, ξ k * V' k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) =
      √(1 - q) * ∫ ξ, (V'' k (fun j => √q * z j + √(1 - q) * ξ j) +
        V' k (fun j => √q * z j + √(1 - q) * ξ j) * V' k (fun j => √q * z j + √(1 - q) * ξ j))
        ∂((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) := by
  let P := Measure.pi fun _ : Fin M => γ
  have hθm : Measurable fun ξ : Fin M → ℝ => fun j : Fin M => √q * z j + √(1 - q) * ξ j := by
    fun_prop
  have hcoord : IsStdGaussianCoord P (fun ξ : Fin M → ℝ => ξ k)
      (fun ξ τ => update ξ k τ) := by
    exact IsStdGaussianCoord.pi (μ := fun _ : Fin M => γ) (j := k)
      isStdGaussianCoord_gaussianReal
  have hc : Integrable (fun ξ : Fin M → ℝ => ξ k) P :=
    integrable_comp_eval (μ := fun _ : Fin M => γ) (i := k) IsGaussian.integrable_id
  have hupd (ξ : Fin M → ℝ) : update ξ k (ξ k) = ξ := update_eq_self k ξ
  have h := hcoord.integral_pi_tilted_mul_eq (J := Unit) hc hupd
    (E := fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))
    (E' := fun ξ => √(1 - q) * V' k (fun j => √q * z j + √(1 - q) * ξ j))
    (hV.measurable.comp hθm)
    (((hV.measurable_partial k).comp hθm).const_mul _) (B := B) (D := √(1 - q) * D)
    (fun ξ => hV.le _) (fun ξ => by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hV.abs_partial_le _ _) (Real.sqrt_nonneg _))
    (fun ξ => by
      simpa only [hupd] using hasDerivAt_comp_field_update_ξ (W := V) (W' := V' k)
        (fun S r => hV.hasDerivAt_comp_update S k r) q z ξ (ξ k))
    () (Φ := fun σ => V' k (fun j => √q * z j + √(1 - q) * σ () j))
    (Φ' := fun σ => √(1 - q) * V'' k (fun j => √q * z j + √(1 - q) * σ () j))
    (((hV.measurable_partial k).comp (by fun_prop)))
    (((hV.measurable_partial₂ k).comp (by fun_prop)).const_mul _) (C := D) (C' := √(1 - q) * D₂)
    (fun σ => hV.abs_partial_le _ _) (fun σ => by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hV.abs_partial₂_le _ _) (Real.sqrt_nonneg _))
    (fun σ => by
      simp only [update_self]
      have := hasDerivAt_comp_field_update_ξ (W := V' k) (W' := V'' k)
        (fun S r => hV.hasDerivAt_partial_comp_update S k r) q z (σ ()) (σ () k)
      simpa only [hupd] using this)
  have hmp := measurePreserving_funUnique (P.tilted fun ξ =>
    V (fun j => √q * z j + √(1 - q) * ξ j)) Unit
  have hprob : IsProbabilityMeasure (P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
    isProbabilityMeasure_tilted_of_ae_le (hV.measurable.comp hθm).aemeasurable
      (ae_of_all _ fun _ => hV.le _)
  have e1 := hmp.integral_comp_of_aestronglyMeasurable
    (g := fun ξ : Fin M → ℝ => ξ k * V' k (fun j => √q * z j + √(1 - q) * ξ j))
    (((measurable_pi_apply k).mul ((hV.measurable_partial k).comp hθm)).aestronglyMeasurable)
  have e2 := hmp.integral_comp_of_aestronglyMeasurable
    (g := fun ξ : Fin M → ℝ => √(1 - q) * V'' k (fun j => √q * z j + √(1 - q) * ξ j) +
      V' k (fun j => √q * z j + √(1 - q) * ξ j) *
        (√(1 - q) * V' k (fun j => √q * z j + √(1 - q) * ξ j)))
    ((((hV.measurable_partial₂ k).comp hθm).const_mul _).add
      (((hV.measurable_partial k).comp hθm).mul
        (((hV.measurable_partial k).comp hθm).const_mul _))).aestronglyMeasurable
  have e1' : (∫ σ : Unit → Fin M → ℝ, σ () k * V' k (fun j => √q * z j + √(1 - q) * σ () j)
      ∂(Measure.pi fun _ : Unit => P.tilted fun ξ =>
        V (fun j => √q * z j + √(1 - q) * ξ j))) =
      ∫ ξ, ξ k * V' k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) := e1
  rw [← e1']
  refine (h.trans e2).trans ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ξ => by ring)

/-- **Stein in `z_k` for the quenched Gibbs average:** averaging over the quenched coordinate
`z_k`, `E z_k ⟨∂_kV⟩ = √q E (⟨∂_k²V⟩ + ⟨(∂_kV)²⟩ - ⟨∂_kV⟩²)`, where `⟨·⟩` is the average over `ξ`
for the Gibbs law with energy `V(√q z + √(1-q) ξ)`. -/
theorem integral_mul_integral_partial_tilted_field_z
    (hV : SmartPathFieldPotential V V' V'' B D D₂) (q : ℝ) (k : Fin M) :
    ∫ z, z k * ∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) ∂(Measure.pi fun _ : Fin M => γ) =
      √q * ∫ z, ((∫ ξ, V'' k (fun j => √q * z j + √(1 - q) * ξ j)
          ∂((Measure.pi fun _ : Fin M => γ).tilted
            fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))) +
        (∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j) * V' k (fun j => √q * z j + √(1 - q) * ξ j)
          ∂((Measure.pi fun _ : Fin M => γ).tilted
            fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))) -
        (∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j)
          ∂((Measure.pi fun _ : Fin M => γ).tilted
            fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))) *
        (∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j)
          ∂((Measure.pi fun _ : Fin M => γ).tilted
            fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))))
        ∂(Measure.pi fun _ : Fin M => γ) := by
  let P := Measure.pi fun _ : Fin M => γ
  have hθm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      fun j : Fin M => √q * p.1 j + √(1 - q) * p.2 j := by fun_prop
  have hEm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      V (fun j => √q * p.1 j + √(1 - q) * p.2 j) := hV.measurable.comp hθm
  have hcoord : IsStdGaussianCoord P (fun z : Fin M → ℝ => z k)
      (fun z τ => update z k τ) :=
    IsStdGaussianCoord.pi (μ := fun _ : Fin M => γ) (j := k) isStdGaussianCoord_gaussianReal
  have hc : Integrable (fun z : Fin M → ℝ => z k) P :=
    integrable_comp_eval (μ := fun _ : Fin M => γ) (i := k) IsGaussian.integrable_id
  have hupd (z : Fin M → ℝ) : update z k (z k) = z := update_eq_self k z
  -- the three averages are measurable and bounded
  have hm1 : Measurable fun z : Fin M → ℝ => ∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j)
      ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
    measurable_integral_tilted_dep (μ := P) hEm ((hV.measurable_partial k).comp hθm)
  have hm2 : Measurable fun z : Fin M → ℝ => ∫ ξ, V'' k (fun j => √q * z j + √(1 - q) * ξ j)
      ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
    measurable_integral_tilted_dep (μ := P) hEm ((hV.measurable_partial₂ k).comp hθm)
  have hm3 : Measurable fun z : Fin M → ℝ => ∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j) *
      V' k (fun j => √q * z j + √(1 - q) * ξ j)
      ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
    measurable_integral_tilted_dep (μ := P) hEm
      (((hV.measurable_partial k).comp hθm).mul ((hV.measurable_partial k).comp hθm))
  have hprob (z : Fin M → ℝ) : IsProbabilityMeasure
      (P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
    isProbabilityMeasure_tilted_of_ae_le
      (hEm.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun _ => hV.le _)
  have hb1 (z : Fin M → ℝ) : |∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j)
      ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))| ≤ D :=
    abs_integral_le_of_forall_abs_le _ fun ξ => hV.abs_partial_le _ _
  have hb2 (z : Fin M → ℝ) : |∫ ξ, V'' k (fun j => √q * z j + √(1 - q) * ξ j)
      ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))| ≤ D₂ :=
    abs_integral_le_of_forall_abs_le _ fun ξ => hV.abs_partial₂_le _ _
  have hb3 (z : Fin M → ℝ) : |∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j) *
      V' k (fun j => √q * z j + √(1 - q) * ξ j)
      ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))| ≤ D * D :=
    abs_integral_le_of_forall_abs_le _ fun ξ => by
      rw [abs_mul]
      exact mul_le_mul (hV.abs_partial_le _ _) (hV.abs_partial_le _ _) (abs_nonneg _)
        (hV.D_nonneg k)
  have h1 : Integrable (fun z : Fin M → ℝ => z k * ∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j)
      ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))) P :=
    hc.bdd_mul_of_abs_le hm1.aestronglyMeasurable (ae_of_all _ hb1) |>.congr
      (ae_of_all _ fun z => mul_comm _ _)
  have h2 : Integrable (fun z : Fin M → ℝ => √q * ((∫ ξ, V'' k (fun j => √q * z j + √(1 - q) * ξ j)
          ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))) +
        (∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j) * V' k (fun j => √q * z j + √(1 - q) * ξ j)
          ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))) -
        (∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j)
          ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))) *
        (∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j)
          ∂(P.tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))))) P := by
    refine integrable_of_measurable_bound (M := √q * (D₂ + D * D + D * D)) ?_ fun z => ?_
    · exact (((hm2.add hm3).sub (hm1.mul hm1))).const_mul _
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      refine (abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (hb2 z) (hb3 z))) ?_)
      rw [abs_mul]
      exact mul_le_mul (hb1 z) (hb1 z) (abs_nonneg _) ((abs_nonneg _).trans (hb1 z))
  refine (hcoord _ _ h1 h2 fun z => ?_).trans (integral_const_mul _ _)
  have hθz (r : ℝ) : Measurable fun ξ : Fin M → ℝ =>
      fun j : Fin M => √q * update z k r j + √(1 - q) * ξ j := by fun_prop
  have hEz (r : ℝ) : Measurable fun ξ : Fin M → ℝ =>
      V (fun j => √q * update z k r j + √(1 - q) * ξ j) := hV.measurable.comp (hθz r)
  have hd := hasDerivAt_integral_tilted_moving (μ := P) (t := z k) (s := Set.univ)
    Filter.univ_mem
    (e := fun r ξ => V (fun j => √q * update z k r j + √(1 - q) * ξ j))
    (e' := fun r ξ => √q * V' k (fun j => √q * update z k r j + √(1 - q) * ξ j))
    (Eventually.of_forall fun r => (Real.measurable_exp.comp (hEz r)).aestronglyMeasurable)
    (integrable_exp_of_ae_le (hEz (z k)).aemeasurable (ae_of_all _ fun _ => hV.le _))
    ((((hV.measurable_partial k).comp (hθz (z k))).const_mul _).mul
      (Real.measurable_exp.comp (hEz (z k)))).aestronglyMeasurable
    (b := fun _ => √q * D * Real.exp B) (integrable_const _)
    (ae_of_all _ fun ξ r _ => abs_mul_exp_le (by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hV.abs_partial_le _ _) (Real.sqrt_nonneg _)) (hV.le _))
    (ae_of_all _ fun ξ r _ => hasDerivAt_comp_field_update_z (W := V) (W' := V' k)
      (fun S r => hV.hasDerivAt_comp_update S k r) q z ξ r)
    (F := fun r ξ => V' k (fun j => √q * update z k r j + √(1 - q) * ξ j))
    (F' := fun r ξ => √q * V'' k (fun j => √q * update z k r j + √(1 - q) * ξ j))
    (Eventually.of_forall fun r => (((hV.measurable_partial k).comp (hθz r))).aestronglyMeasurable)
    ((((hV.measurable_partial₂ k).comp (hθz (z k))).const_mul _).aestronglyMeasurable) (C := D)
    (ae_of_all _ fun ξ r _ => hV.abs_partial_le _ _)
    (b₂ := fun _ => √q * D₂ * Real.exp B) (integrable_const _)
    (ae_of_all _ fun ξ r _ => by
      have := abs_mul_exp_le (x := √q * V'' k (fun j => √q * update z k r j + √(1 - q) * ξ j))
        (c := √q * D₂) (by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hV.abs_partial₂_le _ _) (Real.sqrt_nonneg _))
        (hV.le (fun j => √q * update z k r j + √(1 - q) * ξ j))
      rwa [abs_mul, abs_of_pos (Real.exp_pos _)] at this)
    (ae_of_all _ fun ξ r _ => hasDerivAt_comp_field_update_z (W := V' k) (W' := V'' k)
      (fun S r => hV.hasDerivAt_partial_comp_update S k r) q z ξ r)
  simp only [hupd] at hd
  refine hd.congr_deriv ?_
  have e1 : (∫ a, (V' k fun j => √q * z j + √(1 - q) * a j) *
      (√q * V' k fun j => √q * z j + √(1 - q) * a j)
      ∂(P.tilted fun ξ => V fun j => √q * z j + √(1 - q) * ξ j)) =
      √q * ∫ a, (V' k fun j => √q * z j + √(1 - q) * a j) *
        (V' k fun j => √q * z j + √(1 - q) * a j)
        ∂(P.tilted fun ξ => V fun j => √q * z j + √(1 - q) * ξ j) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun a => by ring)
  rw [integral_const_mul, integral_const_mul, e1]
  ring

/-- Measurability in `z` of a Gibbs average of a measurable function of the field. -/
theorem measurable_integral_tilted_field (hV : Measurable V) {f : (Fin M → ℝ) → ℝ}
    (hf : Measurable f) (q : ℝ) :
    Measurable fun z : Fin M → ℝ => ∫ ξ, f (fun j => √q * z j + √(1 - q) * ξ j)
      ∂((Measure.pi fun _ : Fin M => γ).tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
  measurable_integral_tilted_dep (μ := Measure.pi fun _ : Fin M => γ)
    (hV.comp (by fun_prop)) (hf.comp (by fun_prop))

/-- A Gibbs average of a bounded function of the field is bounded by the same constant. -/
theorem abs_integral_tilted_field_le (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B)
    {f : (Fin M → ℝ) → ℝ} {C : ℝ} (hf : ∀ S, |f S| ≤ C) (q : ℝ) (z : Fin M → ℝ) :
    |∫ ξ, f (fun j => √q * z j + √(1 - q) * ξ j)
      ∂((Measure.pi fun _ : Fin M => γ).tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))| ≤
      C := by
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin M => γ).tilted
      fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
    isProbabilityMeasure_tilted_of_ae_le (hV.comp (by fun_prop)).aemeasurable
      (ae_of_all _ fun _ => hB _)
  exact abs_integral_le_of_forall_abs_le _ fun ξ => hf _

/-- **The `q`-derivative of the quenched pressure is `-(1/2) ∑_k E ⟨∂_kV⟩²`** (Gaussian
integration by parts in `z_k` and in `ξ_k`; the book's (5.101) in the single-replica form, with
`⟨∂_kV⟩²` the square of the Gibbs average). -/
theorem hasDerivAt_integral_log_integral_exp_field_q_eq_neg_half
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q' : ℝ => ∫ z, Real.log (∫ ξ, Real.exp
        (V (fun k => √q' * z k + √(1 - q') * ξ k)) ∂(Measure.pi fun _ : Fin M => γ))
        ∂(Measure.pi fun _ : Fin M => γ))
      (-(1 / 2) * ∑ k, ∫ z, (∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j))) ^ 2
        ∂(Measure.pi fun _ : Fin M => γ)) q := by
  refine (hasDerivAt_integral_log_integral_exp_field_q hV hq).congr_deriv ?_
  have hq0 : 0 < √q := Real.sqrt_pos.2 hq.1
  have hq1 : 0 < √(1 - q) := Real.sqrt_pos.2 (sub_pos.2 hq.2)
  have hVm := hV.measurable
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin M → (Fin M → ℝ) → ℝ, ∀ k z, Φ k z =
      ∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin M → (Fin M → ℝ) → ℝ, ∀ k z, A k z =
      ∫ ξ, V'' k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ Bq : Fin M → (Fin M → ℝ) → ℝ, ∀ k z, Bq k z =
      ∫ ξ, V' k (fun j => √q * z j + √(1 - q) * ξ j) * V' k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) := ⟨_, fun _ _ => rfl⟩
  have hΦm (k) : Measurable (Φ k) := by
    rw [show Φ k = _ from funext (hΦ k)]
    exact measurable_integral_tilted_field hVm (hV.measurable_partial k) q
  have hAm (k) : Measurable (A k) := by
    rw [show A k = _ from funext (hA k)]
    exact measurable_integral_tilted_field hVm (hV.measurable_partial₂ k) q
  have hBm (k) : Measurable (Bq k) := by
    rw [show Bq k = _ from funext (hBq k)]
    exact measurable_integral_tilted_field hVm
      ((hV.measurable_partial k).mul (hV.measurable_partial k)) q
  have hΦb (k z) : |Φ k z| ≤ D := by
    simp only [hΦ]; exact abs_integral_tilted_field_le hVm (fun S => hV.le S)
      (fun S => hV.abs_partial_le k S) q z
  have hAb (k z) : |A k z| ≤ D₂ := by
    simp only [hA]; exact abs_integral_tilted_field_le hVm (fun S => hV.le S)
      (fun S => hV.abs_partial₂_le k S) q z
  have hBb (k z) : |Bq k z| ≤ D * D := by
    simp only [hBq]
    exact abs_integral_tilted_field_le hVm (fun S => hV.le S) (C := D * D) (fun S => by
      rw [abs_mul]
      exact mul_le_mul (hV.abs_partial_le k S) (hV.abs_partial_le k S) (abs_nonneg _)
        (hV.D_nonneg k)) q z
  have S1 (k) : ∫ z, z k * Φ k z ∂(Measure.pi fun _ : Fin M => γ) =
      √q * ∫ z, (A k z + Bq k z - Φ k z * Φ k z) ∂(Measure.pi fun _ : Fin M => γ) := by
    simp only [hΦ, hA, hBq]
    exact integral_mul_integral_partial_tilted_field_z hV q k
  have S2 (k z) : ∫ ξ, ξ k * V' k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) =
      √(1 - q) * (A k z + Bq k z) := by
    simp only [hA, hBq]
    rw [integral_mul_partial_tilted_field_ξ hV q z k, integral_add]
    · have hθm : Measurable fun ξ : Fin M → ℝ => fun j : Fin M => √q * z j + √(1 - q) * ξ j := by
        fun_prop
      have hprob : IsProbabilityMeasure ((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
        isProbabilityMeasure_tilted_of_ae_le (hVm.comp hθm).aemeasurable
          (ae_of_all _ fun _ => hV.le _)
      exact integrable_of_measurable_bound ((hV.measurable_partial₂ k).comp hθm)
        (fun ξ => hV.abs_partial₂_le k _)
    · have hθm : Measurable fun ξ : Fin M → ℝ => fun j : Fin M => √q * z j + √(1 - q) * ξ j := by
        fun_prop
      have hprob : IsProbabilityMeasure ((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
        isProbabilityMeasure_tilted_of_ae_le (hVm.comp hθm).aemeasurable
          (ae_of_all _ fun _ => hV.le _)
      exact integrable_of_measurable_bound (M := D * D)
        (((hV.measurable_partial k).comp hθm).mul ((hV.measurable_partial k).comp hθm))
        (fun ξ => by
          rw [abs_mul]
          exact mul_le_mul (hV.abs_partial_le k _) (hV.abs_partial_le k _) (abs_nonneg _)
            (hV.D_nonneg k))
  have hθm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      fun j : Fin M => √q * p.1 j + √(1 - q) * p.2 j := by fun_prop
  have hinner (z : Fin M → ℝ) : ∫ ξ, ∑ k, V' k (fun j => √q * z j + √(1 - q) * ξ j) *
        (z k / (2 * √q) - ξ k / (2 * √(1 - q)))
        ∂((Measure.pi fun _ : Fin M => γ).tilted fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) =
      ∑ k, (z k / (2 * √q) * Φ k z - 1 / 2 * (A k z + Bq k z)) := by
    have hθz : Measurable fun ξ : Fin M → ℝ => fun j : Fin M => √q * z j + √(1 - q) * ξ j := by
      fun_prop
    have hprob : IsProbabilityMeasure ((Measure.pi fun _ : Fin M => γ).tilted
        fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
      isProbabilityMeasure_tilted_of_ae_le (hVm.comp hθz).aemeasurable
        (ae_of_all _ fun _ => hV.le _)
    have hξi (k : Fin M) : Integrable (fun ξ : Fin M → ℝ => |ξ k|)
        (Measure.pi fun _ : Fin M => γ) :=
      (integrable_comp_eval (μ := fun _ : Fin M => γ) (i := k) IsGaussian.integrable_id).abs
    have hi1 (k : Fin M) : Integrable (fun ξ : Fin M → ℝ =>
        V' k (fun j => √q * z j + √(1 - q) * ξ j)) ((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
      integrable_of_measurable_bound ((hV.measurable_partial k).comp hθz)
        (fun ξ => hV.abs_partial_le k _)
    have hi2 (k : Fin M) : Integrable (fun ξ : Fin M → ℝ =>
        ξ k * V' k (fun j => √q * z j + √(1 - q) * ξ j)) ((Measure.pi fun _ : Fin M => γ).tilted
          fun ξ => V (fun j => √q * z j + √(1 - q) * ξ j)) :=
      integrable_tilted_of_abs_le_envelope (hVm.comp hθz).aemeasurable
        (((measurable_pi_apply k).mul ((hV.measurable_partial k).comp hθz)).aestronglyMeasurable)
        ((hξi k).const_mul D) (ae_of_all _ fun _ => hV.le _)
        (ae_of_all _ fun ξ => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hV.abs_partial_le k _) (abs_nonneg _))
    have e (k : Fin M) : ∀ ξ : Fin M → ℝ, V' k (fun j => √q * z j + √(1 - q) * ξ j) *
        (z k / (2 * √q) - ξ k / (2 * √(1 - q))) =
        z k / (2 * √q) * V' k (fun j => √q * z j + √(1 - q) * ξ j) -
          1 / (2 * √(1 - q)) * (ξ k * V' k (fun j => √q * z j + √(1 - q) * ξ j)) :=
      fun ξ => by ring
    rw [integral_finsetSum _ fun k _ => ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [e k]
      rw [integral_sub ((hi1 k).const_mul _) ((hi2 k).const_mul _), integral_const_mul,
        integral_const_mul, S2 k z, hΦ k z]
      field_simp
    · simp_rw [e k]
      exact ((hi1 k).const_mul _).sub ((hi2 k).const_mul _)
  have hPprob : IsProbabilityMeasure (Measure.pi fun _ : Fin M => γ) := inferInstance
  have hzi (k : Fin M) : Integrable (fun z : Fin M → ℝ => z k) (Measure.pi fun _ : Fin M => γ) :=
    integrable_comp_eval (μ := fun _ : Fin M => γ) (i := k) IsGaussian.integrable_id
  have iΦ (k) : Integrable (Φ k) (Measure.pi fun _ : Fin M => γ) :=
    integrable_of_measurable_bound (hΦm k) (fun z => hΦb k z)
  have iA (k) : Integrable (A k) (Measure.pi fun _ : Fin M => γ) :=
    integrable_of_measurable_bound (hAm k) (fun z => hAb k z)
  have iB (k) : Integrable (Bq k) (Measure.pi fun _ : Fin M => γ) :=
    integrable_of_measurable_bound (hBm k) (fun z => hBb k z)
  have iΦ2 (k) : Integrable (fun z => Φ k z * Φ k z) (Measure.pi fun _ : Fin M => γ) :=
    integrable_of_measurable_bound (M := D * D) ((hΦm k).mul (hΦm k)) (fun z => by
      rw [abs_mul]
      exact mul_le_mul (hΦb k z) (hΦb k z) (abs_nonneg _) (hV.D_nonneg k))
  have iZΦ (k) : Integrable (fun z => z k * Φ k z) (Measure.pi fun _ : Fin M => γ) :=
    (hzi k).mul_bdd (hΦm k).aestronglyMeasurable (ae_of_all _ (hΦb k))
  simp_rw [hinner]
  rw [integral_finsetSum _ fun k _ => ((iZΦ k).div_const (2 * √q)).sub
    (((iA k).add (iB k)).const_mul (1 / 2)) |>.congr (ae_of_all _ fun z => by
      simp only [Pi.sub_apply, Pi.add_apply]; ring), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← hΦ]
  have e : ∀ a : Fin M → ℝ, a k / (2 * √q) * Φ k a - 1 / 2 * (A k a + Bq k a) =
      1 / (2 * √q) * (a k * Φ k a) - 1 / 2 * (A k a + Bq k a) := fun a => by ring
  simp_rw [e]
  have iAB : Integrable (fun z => A k z + Bq k z) (Measure.pi fun _ : Fin M => γ) :=
    (iA k).add (iB k)
  rw [integral_sub ((iZΦ k).const_mul (1 / (2 * √q))) (iAB.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul, S1 k, integral_add (iA k) (iB k)]
  have h3 : ∫ z, (A k z + Bq k z - Φ k z * Φ k z) ∂(Measure.pi fun _ : Fin M => γ) =
      ∫ z, A k z ∂(Measure.pi fun _ : Fin M => γ) + ∫ z, Bq k z ∂(Measure.pi fun _ : Fin M => γ) -
        ∫ z, Φ k z * Φ k z ∂(Measure.pi fun _ : Fin M => γ) := by
    rw [integral_sub iAB (iΦ2 k), integral_add (iA k) (iB k)]
  have h4 : ∫ z, (Φ k z) ^ 2 ∂(Measure.pi fun _ : Fin M => γ) =
      ∫ z, Φ k z * Φ k z ∂(Measure.pi fun _ : Fin M => γ) :=
    integral_congr_ae (ae_of_all _ fun z => sq _)
  rw [h3, h4]
  field_simp
  ring

end FieldPath

section PairPath

variable {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}

/-- **The two-replica pair product of (5.101)**: for two replicas `τ 0, τ 1` sharing `z`,
`c³ ∑_{k₁} ∑_{k₂ ≠ k₁} ∑_{k₃ ≠ k₁} w(θ¹_{k₁}, θ¹_{k₂}) w(θ²_{k₁}, θ²_{k₃})`, `c = 1/(N+1)`,
`θⁱ_k = √q z_k + √(1-q) τ i k`. -/
noncomputable def decoupledPairProduct (N M : ℕ) (w : ℝ → ℝ → ℝ) (q : ℝ) (z : Fin M → ℝ)
    (τ : Fin 2 → Fin M → ℝ) : ℝ :=
  (1 / ((N : ℝ) + 1)) ^ 3 * ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, ∑ k₃ ∈ Finset.univ.erase k₁,
    w (√q * z k₁ + √(1 - q) * τ 0 k₁) (√q * z k₂ + √(1 - q) * τ 0 k₂) *
      w (√q * z k₁ + √(1 - q) * τ 1 k₁) (√q * z k₃ + √(1 - q) * τ 1 k₃)

/-- The pair product is `c ∑_k ∂_kV(θ¹) ∂_kV(θ²)` for the V-statistics energy. -/
theorem decoupledPairProduct_eq (N M : ℕ) (w : ℝ → ℝ → ℝ) (q : ℝ) (z : Fin M → ℝ)
    (τ : Fin 2 → Fin M → ℝ) :
    decoupledPairProduct N M w q z τ = (1 / ((N : ℝ) + 1)) * ∑ k,
      pairFieldPartial (1 / ((N : ℝ) + 1)) w k (fun j => √q * z j + √(1 - q) * τ 0 j) *
        pairFieldPartial (1 / ((N : ℝ) + 1)) w k (fun j => √q * z j + √(1 - q) * τ 1 j) := by
  simp only [decoupledPairProduct, pairFieldPartial_def]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  ring

/-- For fixed `z`, the two-replica Gibbs average of the pair product is `c ∑_k ⟨∂_kV⟩²`: the two
replicas are independent given `z`. -/
theorem integral_decoupledPairProduct (hu : PairPotential u w w₁ D) (N M : ℕ) (q : ℝ)
    (z : Fin M → ℝ) :
    ∫ τ : Fin 2 → Fin M → ℝ, decoupledPairProduct N M w q z τ
      ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin M => γ).tilted
        fun ξ => pairFieldEnergy (1 / ((N : ℝ) + 1)) u (fun j => √q * z j + √(1 - q) * ξ j)) =
      (1 / ((N : ℝ) + 1)) * ∑ k, (∫ ξ, pairFieldPartial (1 / ((N : ℝ) + 1)) w k
        (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted fun ξ =>
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u (fun j => √q * z j + √(1 - q) * ξ j))) ^ 2 := by
  set c : ℝ := 1 / ((N : ℝ) + 1) with hc
  have hV := hu.toField (M := M) c
  have hθm : Measurable fun ξ : Fin M → ℝ => fun j : Fin M => √q * z j + √(1 - q) * ξ j := by
    fun_prop
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : Fin M => γ).tilted
      fun ξ => pairFieldEnergy c u (fun j => √q * z j + √(1 - q) * ξ j)) :=
    isProbabilityMeasure_tilted_of_ae_le (hV.measurable.comp hθm).aemeasurable
      (ae_of_all _ fun _ => hV.le _)
  have hPm (k : Fin M) : Measurable fun ξ : Fin M → ℝ =>
      pairFieldPartial c w k (fun j => √q * z j + √(1 - q) * ξ j) :=
    (hV.measurable_partial k).comp hθm
  simp_rw [decoupledPairProduct_eq]
  rw [integral_const_mul]
  congr 1
  have hint (k : Fin M) : Integrable (fun τ : Fin 2 → Fin M → ℝ =>
      pairFieldPartial (1 / ((N : ℝ) + 1)) w k (fun j => √q * z j + √(1 - q) * τ 0 j) *
        pairFieldPartial (1 / ((N : ℝ) + 1)) w k (fun j => √q * z j + √(1 - q) * τ 1 j))
      (Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin M => γ).tilted fun ξ =>
        pairFieldEnergy c u (fun j => √q * z j + √(1 - q) * ξ j)) :=
    integrable_of_measurable_bound
      (M := (|c| * M * D) * (|c| * M * D))
      (((hPm k).comp (measurable_pi_apply 0)).mul ((hPm k).comp (measurable_pi_apply 1)))
      (fun τ => by
        rw [abs_mul]
        exact mul_le_mul (hV.abs_partial_le k _) (hV.abs_partial_le k _) (abs_nonneg _)
          (hV.D_nonneg k))
  rw [integral_finsetSum _ fun k _ => hint k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_pi_mul_of_ne (ν := (Measure.pi fun _ : Fin M => γ).tilted fun ξ =>
    pairFieldEnergy c u (fun j => √q * z j + √(1 - q) * ξ j)) (i := (0 : Fin 2)) (j := 1)
    (by decide) (hPm k) (hPm k), sq]

/-- **(5.101)** The `q`-derivative of the pressure `p*_{N,M}(q)` is
`-(1/2) 𝔼⟨(1/(N+1))³ ∑_{k₁} ∑_{k₂≠k₁} ∑_{k₃≠k₁} w(θ¹_{k₁},θ¹_{k₂}) w(θ²_{k₁},θ²_{k₃})⟩`, the
average over two replicas sharing `z` (Gaussian integration by parts in `z_k` and `ξ_k`). -/
theorem hasDerivAt_pStar_q (hu : PairPotential u w w₁ D) {N M : ℕ} {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q' : ℝ => pStar[N, M, u, q'])
      (-(1 / 2) * 𝔼ξ₂⟨decoupledPairProduct N M w q z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q]) q := by
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  refine ((hasDerivAt_integral_log_integral_exp_field_q_eq_neg_half hV hq).const_mul
    (1 / ((N : ℝ) + 1))).congr_deriv ?_
  simp_rw [integral_decoupledPairProduct hu N M q]
  have hVm := hV.measurable
  have hi (k : Fin M) : Integrable (fun z : Fin M → ℝ =>
      (∫ ξ, pairFieldPartial (1 / ((N : ℝ) + 1)) w k (fun j => √q * z j + √(1 - q) * ξ j)
        ∂((Measure.pi fun _ : Fin M => γ).tilted fun ξ =>
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u (fun j => √q * z j + √(1 - q) * ξ j))) ^ 2)
      (Measure.pi fun _ : Fin M => γ) :=
    integrable_of_measurable_bound (M := (|1 / ((N : ℝ) + 1)| * M * D) ^ 2)
      ((measurable_integral_tilted_field hVm (hV.measurable_partial k) q).pow_const 2)
      (fun z => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_integral_tilted_field_le hVm (fun S => hV.le S)
            (fun S => hV.abs_partial_le k S) q z) 2)
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hi k]
  ring

end PairPath

/-- `q ↦ p*_{N,M}(q)` is continuous, for a bounded continuous `u`. -/
theorem continuous_pStar_q {N M : ℕ} {u : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : ∀ x y, |u x y| ≤ D) (huc : Continuous (uncurry u)) :
    Continuous fun q : ℝ => pStar[N, M, u, q] := by
  let c := 1 / ((N : ℝ) + 1)
  let P := Measure.pi fun _ : Fin M => γ
  let B := |c| / 2 * (M : ℝ) ^ 2 * D
  let V : (Fin M → ℝ) → ℝ := pairFieldEnergy c u
  have hVc : Continuous V := by
    have hfun : V = fun S : Fin M → ℝ =>
        c / 2 * ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, u (S k₁) (S k₂) :=
      funext fun S => pairFieldEnergy_def c u S
    rw [hfun]
    fun_prop
  have hVb (S : Fin M → ℝ) : |V S| ≤ B := by
    simpa only [V, pairFieldEnergy_def, card_univ, Fintype.card_fin] using
      abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin M)) S
  have hθq (z ξ : Fin M → ℝ) : Continuous fun q : ℝ =>
      fun k : Fin M => √q * z k + √(1 - q) * ξ k := by fun_prop
  have hθξ (q : ℝ) (z : Fin M → ℝ) : Continuous fun ξ : Fin M → ℝ =>
      fun k : Fin M => √q * z k + √(1 - q) * ξ k := by fun_prop
  have hθp (q : ℝ) : Continuous fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      fun k : Fin M => √q * p.1 k + √(1 - q) * p.2 k := by fun_prop
  -- the inner partition function is continuous in `q`, uniformly bounded
  have hinner (z : Fin M → ℝ) : Continuous fun q : ℝ =>
      Real.log (∫ ξ, Real.exp (V (fun k => √q * z k + √(1 - q) * ξ k)) ∂P) := by
    refine Continuous.log ?_ fun q => ?_
    · refine continuous_of_dominated (bound := fun _ => Real.exp B) (fun q => ?_)
        (fun q => ae_of_all _ fun ξ => ?_) (integrable_const _) (ae_of_all _ fun ξ => ?_)
      · exact (Real.continuous_exp.comp (hVc.comp (hθξ q z))).measurable.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hVb _))
      · exact (Real.continuous_exp.comp (hVc.comp (hθq z ξ)))
    · exact (integral_exp_pos_of_ae_le (C := B)
        ((hVc.comp (hθξ q z)).measurable.aemeasurable)
        (ae_of_all _ fun ξ => (le_abs_self _).trans (hVb _))).ne'
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ => B) (fun q => ?_)
    (fun q => ae_of_all _ fun z => ?_) (integrable_const _) (ae_of_all _ fun z => hinner z)
  · refine Real.measurable_log.comp_aemeasurable ?_ |>.aestronglyMeasurable
    have hm := (Real.continuous_exp.comp (hVc.comp (hθp q))).measurable.stronglyMeasurable
    exact (hm.integral_prod_right').measurable.aemeasurable
  · rw [Real.norm_eq_abs]
    exact abs_log_integral_exp_le_of_ae_abs_le
      ((hVc.comp (hθξ q z)).measurable.aemeasurable) (ae_of_all _ fun ξ => hVb _)

/-- `q ↦ p*_{N,M}(q)` is continuous on `[0, 1]`. -/
theorem continuousOn_pStar_q {N M : ℕ} {u : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : ∀ x y, |u x y| ≤ D) (huc : Continuous (uncurry u)) :
    ContinuousOn (fun q : ℝ => pStar[N, M, u, q]) (Set.Icc 0 1) :=
  (continuous_pStar_q hu huc).continuousOn

end SpinGlasses

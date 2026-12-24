/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TiltedSteinRatio
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.LogPartitionPowerMoments

/-!
# Integration by parts in the constraint fields, with a power of the free energy

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, proof of
Eqs. (2.107)--(2.108).

## Main statements

* `stein_tilted_unit_replica_deriv_mul_comp_log`: a Stein identity for one replica, multiplied by
  `G(log Z_w(w))`, with zero diagonal covariance; a case of
  `stein_tilted_replica_ratio_mul_comp_log`;
* `integral_interpolating_field_deriv_ibp_pow`: the integration by parts for the constraint `k` of
  the `s`-interpolating Hamiltonian, multiplied by the power `(A(s, ω) - a)^m` of the centered free
  energy. The last constraint is split off from the system and the other constraints follow by
  exchange.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-! ### A log-weighted Stein identity for one replica -/

/-- **Log-weighted marked-replica Stein identity for `deriv u` with zero diagonal covariance.**
Let `μ₀` be a probability measure on `α` with measurable projection `π : α → L` onto a finite set
`L`, and let `Z_w w = ∫ q, exp(u(S(w, q))) d(μ₀ × γ_aux)`. Under `SmartPathPotential₂`,
`W_sh τ₁ ⬝ᵥ α_sh τ₂ = (1 / 2) * c τ₁ τ₂`, `W_sh τ ⬝ᵥ α_sh τ + W_aux τ ⬝ᵥ α_aux τ = 0`, and `G`
differentiable with bounded value and derivative on `[-|B|, |B|]`:
`𝔼_w[⟨Wt(y) u'(S(w, y))⟩_{ν_w} * G(log Z_w(w))] =
  (1 / 2) * 𝔼_w[⟨c(π σ_0, π σ_1) u'(S(w, σ_0)) u'(S(w, σ_1))⟩_{ν_w^{⊗2}} *
    (G'(log Z_w(w)) - G(log Z_w(w)))]`. -/
theorem stein_tilted_unit_replica_deriv_mul_comp_log
    {α L K_sh K_aux : Type*} [MeasurableSpace α]
    [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [Fintype K_sh] [Fintype K_aux]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (π : α → L) (hπ : Measurable π)
    (α_sh W_sh : L → K_sh → ℝ) (α_aux W_aux : L → K_aux → ℝ)
    {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    (c : L → L → ℝ)
    (hcov_sh : ∀ τ₁ τ₂, W_sh τ₁ ⬝ᵥ α_sh τ₂ = (1 / 2) * c τ₁ τ₂)
    (hcov_diag : ∀ τ, W_sh τ ⬝ᵥ α_sh τ + W_aux τ ⬝ᵥ α_aux τ = 0)
    {G : ℝ → ℝ} (hG : Differentiable ℝ G) {CG CG' : ℝ}
    (hGb : ∀ t ∈ Set.Icc (-|B|) |B|, |G t| ≤ CG)
    (hGd : ∀ t ∈ Set.Icc (-|B|) |B|, |deriv G t| ≤ CG') :
    let γ_sh := Measure.pi fun _ : K_sh => gaussianReal 0 1
    let γ_aux := Measure.pi fun _ : K_aux => gaussianReal 0 1
    let S (w : K_sh → ℝ) (y : α × (K_aux → ℝ)) : ℝ :=
      α_sh (π y.1) ⬝ᵥ w + α_aux (π y.1) ⬝ᵥ y.2
    let Wt (w : K_sh → ℝ) (y : α × (K_aux → ℝ)) : ℝ :=
      W_sh (π y.1) ⬝ᵥ w + W_aux (π y.1) ⬝ᵥ y.2
    let Z_w (w : K_sh → ℝ) : ℝ := ∫ y, Real.exp (u (S w y)) ∂(μ₀.prod γ_aux)
    ∫ w, (∫ y : α × (K_aux → ℝ), Wt w y * deriv u (S w y)
        ∂((μ₀.prod γ_aux).tilted (fun y => u (S w y)))) * G (Real.log (Z_w w)) ∂γ_sh =
      (1 / 2) * ∫ w, (∫ σ : Option Unit → α × (K_aux → ℝ),
        c (π (σ (some ())).1) (π (σ none).1) *
          deriv u (S w (σ (some ()))) * deriv u (S w (σ none))
        ∂(Measure.pi fun _ : Option Unit => (μ₀.prod γ_aux).tilted (fun y => u (S w y)))) *
        (deriv G (Real.log (Z_w w)) - G (Real.log (Z_w w))) ∂γ_sh := by
  intro γ_sh γ_aux S Wt Z_w
  have hB_abs : ∀ x, |u x| ≤ |B| := fun x => (hu.abs_le x).trans (le_abs_self B)
  have hψ_deriv := hu.hasDerivAt_deriv_mul_exp
  have hst := stein_tilted_replica_ratio_mul_comp_log (R := Unit) (μ₀ := μ₀)
    (π := π) hπ α_sh W_sh α_aux W_aux
    hu.differentiable hB_abs hu.abs_deriv_le
    (fun _ => deriv u)
    (fun _ x => (hψ_deriv x).differentiableAt)
    (M₀ := fun _ => |D₁|) (M' := fun _ => (|D₂| + |D₁| ^ 2) * Real.exp |B|)
    (fun _ x => hu.abs_deriv_le_abs x)
    (fun _ x => by
      rw [(hψ_deriv x).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ?_ (Real.exp_le_exp.2 (hu.le_abs x)) (Real.exp_pos _).le (by positivity)
      refine (abs_add_le _ _).trans (add_le_add
        ((hu.abs_deriv₂_le x).trans (le_abs_self D₂)) ?_)
      rw [abs_mul, sq]
      exact mul_le_mul (hu.abs_deriv_le_abs x) (hu.abs_deriv_le_abs x)
        (abs_nonneg _) (abs_nonneg _))
    (fun _ x => deriv (deriv u) x + deriv u x * deriv u x)
    (fun _ x => (hψ_deriv x).deriv)
    hG hGb hGd () (f := fun _ => (1 : ℝ)) (integrable_const 1)
  have hlhs_eq :
      (∫ w, (∫ y : α × (K_aux → ℝ), Wt w y * deriv u (S w y)
          ∂((μ₀.prod γ_aux).tilted (fun y => u (S w y)))) * G (Real.log (Z_w w)) ∂γ_sh) =
      ∫ w, (∫ σ : Unit → α × (K_aux → ℝ),
          1 * Wt w (σ ()) * (∏ r_u : Unit, deriv u (S w (σ r_u)))
          ∂(Measure.pi fun _ : Unit => (μ₀.prod γ_aux).tilted (fun y => u (S w y)))) *
        G (Real.log (Z_w w)) ∂γ_sh := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    congr 1
    let ν_w := (μ₀.prod γ_aux).tilted (fun y => u (S w y))
    have hmS : Measurable (S w) :=
      ((measurable_of_finite fun m => α_sh m ⬝ᵥ w).comp (hπ.comp measurable_fst)).add
        (((measurable_of_finite α_aux).comp (hπ.comp measurable_fst)).dotProduct measurable_snd)
    have hmWt : Measurable (Wt w) :=
      ((measurable_of_finite fun m => W_sh m ⬝ᵥ w).comp (hπ.comp measurable_fst)).add
        (((measurable_of_finite W_aux).comp (hπ.comp measurable_fst)).dotProduct measurable_snd)
    have hm_y : Measurable fun y : α × (K_aux → ℝ) => Wt w y * deriv u (S w y) :=
      hmWt.mul ((measurable_deriv u).comp hmS)
    have : SigmaFinite ν_w := by
      have : IsProbabilityMeasure ν_w :=
        isProbabilityMeasure_tilted_of_ae_le (hu.measurable.comp hmS).aemeasurable
          (ae_of_all _ fun _ => hu.le_abs _)
      infer_instance
    rw [← (measurePreserving_funUnique ν_w Unit).integral_comp_of_aestronglyMeasurable
      hm_y.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun σ => by
      simp [Finset.univ_unique])
  rw [hlhs_eq, hst]
  have hdiag_zero :
      (∑ j : Unit, ∫ w, (∫ σ : Unit → α × (K_aux → ℝ),
        1 * (W_sh (π (σ ()).1) ⬝ᵥ α_sh (π (σ j).1) +
            if () = j then W_aux (π (σ ()).1) ⬝ᵥ α_aux (π (σ j).1) else 0) *
          ((deriv (deriv u) (S w (σ j)) + deriv u (S w (σ j)) * deriv u (S w (σ j))) *
            ∏ r_u ∈ Finset.univ.erase j, deriv u (S w (σ r_u)))
        ∂(Measure.pi fun _ : Unit => (μ₀.prod γ_aux).tilted (fun y => u (S w y)))) *
        G (Real.log (Z_w w)) ∂γ_sh) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : j = () := Subsingleton.elim _ _
    subst hj
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun w => ?_)).trans
      (integral_zero _ ℝ)
    dsimp only
    have hin : (∫ σ : Unit → α × (K_aux → ℝ),
        1 * (W_sh (π (σ ()).1) ⬝ᵥ α_sh (π (σ ()).1) +
            if () = () then W_aux (π (σ ()).1) ⬝ᵥ α_aux (π (σ ()).1) else 0) *
          ((deriv (deriv u) (S w (σ ())) + deriv u (S w (σ ())) * deriv u (S w (σ ()))) *
            ∏ r_u ∈ Finset.univ.erase (), deriv u (S w (σ r_u)))
        ∂(Measure.pi fun _ : Unit => (μ₀.prod γ_aux).tilted (fun y => u (S w y)))) = 0 := by
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun σ => ?_)).trans
        (integral_zero _ ℝ)
      dsimp only
      simp only [↓reduceIte, hcov_diag (π (σ ()).1)]
      ring
    rw [hin, zero_mul]
  rw [hdiag_zero, zero_add]
  simp only [Fintype.card_unique, Nat.cast_one]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  simp only [one_mul]
  rw [← mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  simp only [Finset.univ_unique, Finset.prod_singleton, hcov_sh]
  ring

/-! ### The last constraint, and all constraints by exchange -/

private lemma log_interpPartition_last_split_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ)
    (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1)
    let μ₀_base := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let γ_aux := Measure.pi fun _ : Unit => gaussianReal 0 1
    let ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) :=
      ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2)
    let w : (Fin (N + 1) ⊕ Unit) → ℝ :=
      Sum.elim (ω.1.1 (Fin.last M)) (fun _ => ω.1.2 (Fin.last M))
    let E₀ (x₀ : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k' : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω₀.1.1 k' i * ((x₀.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω₀.1.2 k' + Real.sqrt (1 - q) * x₀.2 k'))) +
      ∑ i : Fin (N + 1), ((x₀.1 i : ℤ) * Real.sqrt (1 - s) * ω₀.2 i * Real.sqrt r)
    let E_s (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
      (∑ k' : Fin (M + 1), u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k'))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let α_sh (τ : Fin (N + 1) → ℤˣ) : (Fin (N + 1) ⊕ Unit) → ℝ :=
      Sum.elim (fun i => Real.sqrt s * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
        (fun _ => Real.sqrt (1 - s) * Real.sqrt q)
    let α_aux (_ : Fin (N + 1) → ℤˣ) : Unit → ℝ := fun _ => Real.sqrt (1 - s) * Real.sqrt (1 - q)
    Real.log (∫ x, Real.exp (E_s x) ∂μ_s) =
      Real.log (∫ x₀, Real.exp (E₀ x₀) ∂μ₀_base) +
        Real.log (∫ y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
          Real.exp (u (α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2))
            ∂((μ₀_base.tilted E₀).prod γ_aux)) := by
  intro μ_s μ₀_base γ_aux ω₀ w E₀ E_s α_sh α_aux
  let e_u : ℝ ≃ᵐ (Unit → ℝ) := (MeasurableEquiv.funUnique Unit ℝ).symm
  have hmp_u : MeasurePreserving ⇑e_u (gaussianReal 0 1) γ_aux :=
    (measurePreserving_funUnique (gaussianReal 0 1) Unit).symm
  let e_st : ((Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) ≃ᵐ
      ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) :=
    (interpStateLastSplit (N + 1) M).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e_u)
  have hmp_st : MeasurePreserving ⇑e_st μ_s (μ₀_base.prod γ_aux) :=
    ((MeasurePreserving.id μ₀_base).prod hmp_u).comp
      (measurePreserving_interpStateLastSplit (N + 1) M)
  have he_st_apply (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) :
      e_st x = ((x.1, Fin.init x.2), fun _ => x.2 (Fin.last M)) := by
    change (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e_u
      (interpStateLastSplit (N + 1) M x)) = _
    rw [interpStateLastSplit_apply]; rfl
  let V_y (y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) : ℝ :=
    u (α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2)
  have hVy_m : Measurable V_y := by
    have ha1 : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
        α_sh y.1.1 ⬝ᵥ w :=
      Finset.measurable_sum _ fun idx _ =>
        ((measurable_of_finite fun τ => α_sh τ idx).comp
          (measurable_fst.comp measurable_fst)).mul_const _
    have ha2 : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
        α_aux y.1.1 ⬝ᵥ y.2 := by
      simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
      exact measurable_const.mul ((measurable_pi_apply ()).comp measurable_snd)
    exact hu.comp (ha1.add ha2)
  have hE₀_m := measurable_interpEnergy_slice (L := N + 1) (M := M) hu s q r ω₀
  have hE₀_int : Integrable (fun x₀ => Real.exp (E₀ x₀)) μ₀_base :=
    integrable_exp_of_ae_le hE₀_m.aemeasurable (ae_of_all _ (interpEnergy_le hB s q r ω₀))
  have hZ₀_pos : 0 < ∫ x₀, Real.exp (E₀ x₀) ∂μ₀_base := integral_exp_pos hE₀_int
  have hμ₀_prob : IsProbabilityMeasure (μ₀_base.tilted E₀) := isProbabilityMeasure_tilted hE₀_int
  have hZw_pos : 0 < ∫ y, Real.exp (V_y y) ∂((μ₀_base.tilted E₀).prod γ_aux) :=
    integral_exp_pos_of_ae_le hVy_m.aemeasurable (ae_of_all _ fun _ => hB _)
  have hE_split (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) :
      E_s x = E₀ (e_st x).1 + V_y (e_st x) := by
    rw [he_st_apply]
    dsimp only [E_s, E₀, ω₀, V_y, α_sh, α_aux, w]
    rw [Fin.sum_univ_castSucc, sumElim_dotProduct_sumElim]
    simp only [Fin.init_def, dotProduct, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    have h1 : (∑ i : Fin (N + 1),
        Real.sqrt s * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((x.1 i : ℤ) : ℝ) *
          ω.1.1 (Fin.last M) i) =
      ∑ i : Fin (N + 1),
        Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ *
          (ω.1.1 (Fin.last M) i * ((x.1 i : ℤ) : ℝ))) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    have hlast : (∑ i : Fin (N + 1),
          Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ *
            (ω.1.1 (Fin.last M) i * ((x.1 i : ℤ) : ℝ)))) +
        Real.sqrt (1 - s) *
          (Real.sqrt q * ω.1.2 (Fin.last M) + Real.sqrt (1 - q) * x.2 (Fin.last M)) =
      (∑ i : Fin (N + 1),
          Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ *
            (ω.1.1 (Fin.last M) i * ((x.1 i : ℤ) : ℝ))) +
        Real.sqrt (1 - s) * Real.sqrt q * ω.1.2 (Fin.last M)) +
        Real.sqrt (1 - s) * Real.sqrt (1 - q) * x.2 (Fin.last M) := by
      ring
    rw [hlast]; ring
  have hZ_prod : ∫ x, Real.exp (E_s x) ∂μ_s =
      (∫ x₀, Real.exp (E₀ x₀) ∂μ₀_base) *
        ∫ y, Real.exp (V_y y) ∂((μ₀_base.tilted E₀).prod γ_aux) := by
    have h_sum_m : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
        Real.exp (E₀ y.1 + V_y y) :=
      Real.measurable_exp.comp ((hE₀_m.comp measurable_fst).add hVy_m)
    have h1 : ∫ x, Real.exp (E_s x) ∂μ_s =
        ∫ y, Real.exp (E₀ y.1 + V_y y) ∂(μ₀_base.prod γ_aux) := by
      simp_rw [hE_split]
      exact hmp_st.integral_comp_of_aestronglyMeasurable h_sum_m.aestronglyMeasurable
    rw [h1]
    have hprod_i : Integrable (fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
        Real.exp (V_y y) * Real.exp (E₀ y.1)) (μ₀_base.prod γ_aux) := by
      refine (hE₀_int.comp_fst γ_aux |>.const_mul (Real.exp B)).mono'
        (Real.measurable_exp.comp hVy_m |>.mul
          (Real.measurable_exp.comp (hE₀_m.comp measurable_fst))).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hB _)) (Real.exp_pos _).le
    have h_fub1 : ∫ y, Real.exp (E₀ y.1 + V_y y) ∂(μ₀_base.prod γ_aux) =
        ∫ x₀, (∫ η, Real.exp (V_y (x₀, η)) ∂γ_aux) * Real.exp (E₀ x₀) ∂μ₀_base := by
      have heq_y : (fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
          Real.exp (E₀ y.1 + V_y y)) =
          fun y => Real.exp (V_y y) * Real.exp (E₀ y.1) :=
        funext fun _ => by rw [add_comm, Real.exp_add]
      rw [heq_y, integral_prod _ hprod_i]
      exact integral_congr_ae (ae_of_all _ fun x₀ => by
        dsimp only
        exact integral_mul_const (Real.exp (E₀ x₀)) (fun η => Real.exp (V_y (x₀, η))))
    have hVy_int_t : Integrable (fun y => Real.exp (V_y y)) ((μ₀_base.tilted E₀).prod γ_aux) :=
      integrable_exp_of_ae_le hVy_m.aemeasurable (ae_of_all _ fun _ => hB _)
    rw [h_fub1, integral_prod _ hVy_int_t, integral_tilted_eq_div]
    exact (mul_div_cancel₀ _ hZ₀_pos.ne').symm
  rw [hZ_prod, Real.log_mul hZ₀_pos.ne' hZw_pos.ne']

private theorem interp_field_deriv_pow_stein_fixed_disorder
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (r a : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (m : ℕ)
    (ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
    let μ₀_base := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E₀ (x₀ : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k' : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω₀.1.1 k' i * ((x₀.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω₀.1.2 k' + Real.sqrt (1 - q) * x₀.2 k'))) +
      ∑ i : Fin (N + 1), ((x₀.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω₀.2 i * Real.sqrt r
    let μ₀ := μ₀_base.tilted E₀
    let A₀ : ℝ := ((N : ℝ) + 1)⁻¹ * Real.log (∫ x₀, Real.exp (E₀ x₀) ∂μ₀_base)
    let γ_sh := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let γ_aux := Measure.pi fun _ : Unit => gaussianReal 0 1
    let α_sh (τ : Fin (N + 1) → ℤˣ) : (Fin (N + 1) ⊕ Unit) → ℝ :=
      Sum.elim (fun i => Real.sqrt s * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
        (fun _ => Real.sqrt (1 - s) * Real.sqrt q)
    let W_sh (τ : Fin (N + 1) → ℤˣ) : (Fin (N + 1) ⊕ Unit) → ℝ :=
      Sum.elim (fun i => (1 / (2 * Real.sqrt s)) * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
        (fun _ => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt q)
    let α_aux (_ : Fin (N + 1) → ℤˣ) : Unit → ℝ := fun _ => Real.sqrt (1 - s) * Real.sqrt (1 - q)
    let W_aux (_ : Fin (N + 1) → ℤˣ) : Unit → ℝ :=
      fun _ => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - q)
    let Z_w (w : (Fin (N + 1) ⊕ Unit) → ℝ) : ℝ :=
      ∫ y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
        Real.exp (u (α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2)) ∂(μ₀.prod γ_aux)
    ∫ w, (∫ σ : Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
        1 * (W_sh (σ ()).1.1 ⬝ᵥ w + W_aux (σ ()).1.1 ⬝ᵥ (σ ()).2) *
          (∏ r_u : Unit, deriv u (α_sh (σ r_u).1.1 ⬝ᵥ w + α_aux (σ r_u).1.1 ⬝ᵥ (σ r_u).2))
        ∂(Measure.pi fun _ : Unit => (μ₀.prod γ_aux).tilted
          (fun y => u (α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2)))) *
        (A₀ + ((N : ℝ) + 1)⁻¹ * Real.log (Z_w w) - a) ^ m ∂γ_sh =
      (1 / 2) * ∫ w, (∫ σ : Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
        ((((N : ℝ) + 1)⁻¹ * ∑ i,
            (((σ (some ())).1.1 i : ℤ) : ℝ) * (((σ none).1.1 i : ℤ) : ℝ)) - q) *
          deriv u (α_sh (σ (some ())).1.1 ⬝ᵥ w + α_aux (σ (some ())).1.1 ⬝ᵥ (σ (some ())).2) *
          deriv u (α_sh (σ none).1.1 ⬝ᵥ w + α_aux (σ none).1.1 ⬝ᵥ (σ none).2)
        ∂(Measure.pi fun _ : Option Unit => (μ₀.prod γ_aux).tilted
          (fun y => u (α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2)))) *
        ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A₀ + ((N : ℝ) + 1)⁻¹ * Real.log (Z_w w) - a) ^ (m - 1) -
          (A₀ + ((N : ℝ) + 1)⁻¹ * Real.log (Z_w w) - a) ^ m) ∂γ_sh := by
  intro μ₀_base E₀ μ₀ A₀ γ_sh γ_aux α_sh W_sh α_aux W_aux Z_w
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu.measurable (fun x => hu.le x) s q r ω₀
  obtain ⟨hGd, hhd, hGb_Icc, hGd_Icc⟩ :=
    differentiable_and_abs_le_shift_pow_on_Icc A₀ a ((N : ℝ) + 1) (by positivity) m
  have hst := stein_tilted_unit_replica_deriv_mul_comp_log μ₀ Prod.fst measurable_fst
    α_sh W_sh α_aux W_aux hu
    (fun τ₁ τ₂ => (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ₁ i : ℤ) : ℝ) * ((τ₂ i : ℤ) : ℝ)) - q)
    (interp_stein_cov_shared hs hq.1) (interp_stein_cov_diag hs hq)
    hGd (hGb_Icc (abs_nonneg B)) (hGd_Icc (abs_nonneg B))
  dsimp only at hst
  have hlhs_u :
      (∫ w, (∫ σ : Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
          1 * (W_sh (σ ()).1.1 ⬝ᵥ w + W_aux (σ ()).1.1 ⬝ᵥ (σ ()).2) *
            (∏ r_u : Unit, deriv u (α_sh (σ r_u).1.1 ⬝ᵥ w + α_aux (σ r_u).1.1 ⬝ᵥ (σ r_u).2))
          ∂(Measure.pi fun _ : Unit => (μ₀.prod γ_aux).tilted
            (fun y => u (α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2)))) *
        (A₀ + ((N : ℝ) + 1)⁻¹ * Real.log (Z_w w) - a) ^ m ∂γ_sh) =
      ∫ w, (∫ y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
          (W_sh y.1.1 ⬝ᵥ w + W_aux y.1.1 ⬝ᵥ y.2) *
            deriv u (α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2)
          ∂((μ₀.prod γ_aux).tilted (fun y => u (α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2)))) *
        (A₀ + ((N : ℝ) + 1)⁻¹ * Real.log (Z_w w) - a) ^ m ∂γ_sh := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only; congr 1
    let ν_w := (μ₀.prod γ_aux).tilted (fun y => u (α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2))
    have hVp_m : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
        u (α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2) := by
      have ha1 : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
          α_sh y.1.1 ⬝ᵥ w :=
        Finset.measurable_sum _ fun idx _ =>
          ((measurable_of_finite fun τ => α_sh τ idx).comp
            (measurable_fst.comp measurable_fst)).mul_const _
      have ha2 : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
          α_aux y.1.1 ⬝ᵥ y.2 := by
        simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
        exact measurable_const.mul ((measurable_pi_apply ()).comp measurable_snd)
      exact hu.measurable.comp (ha1.add ha2)
    have hm_y : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
        (W_sh y.1.1 ⬝ᵥ w + W_aux y.1.1 ⬝ᵥ y.2) *
          deriv u (α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2) := by
      have hw1 : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
          W_sh y.1.1 ⬝ᵥ w :=
        Finset.measurable_sum _ fun idx _ =>
          ((measurable_of_finite fun τ => W_sh τ idx).comp
            (measurable_fst.comp measurable_fst)).mul_const _
      have hw2 : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
          W_aux y.1.1 ⬝ᵥ y.2 := by
        simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
        exact measurable_const.mul ((measurable_pi_apply ()).comp measurable_snd)
      have ha1 : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
          α_sh y.1.1 ⬝ᵥ w + α_aux y.1.1 ⬝ᵥ y.2 := by
        have ha_sh : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
            α_sh y.1.1 ⬝ᵥ w :=
          Finset.measurable_sum _ fun idx _ =>
            ((measurable_of_finite fun τ => α_sh τ idx).comp
              (measurable_fst.comp measurable_fst)).mul_const _
        have ha_aux : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
            α_aux y.1.1 ⬝ᵥ y.2 := by
          simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
          exact measurable_const.mul ((measurable_pi_apply ()).comp measurable_snd)
        exact ha_sh.add ha_aux
      exact (hw1.add hw2).mul ((measurable_deriv u).comp ha1)
    rw [← (measurePreserving_funUnique ν_w Unit).integral_comp_of_aestronglyMeasurable
      hm_y.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun σ => by
      simp [Finset.univ_unique])
  rw [hlhs_u, hst]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  congr 2
  exact (hhd (Real.log (Z_w w))).deriv

private lemma interp_stein_pow_split_identities
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    (q r s : ℝ)
    (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1)
    let μ₀_base := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let γ_aux := Measure.pi fun _ : Unit => gaussianReal 0 1
    let splitΩ : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        ((Fin (N + 1) ⊕ Unit) → ℝ) :=
      (((Fin.init ω.1.1, Fin.init ω.1.2), ω.2),
        Sum.elim (ω.1.1 (Fin.last M)) (fun _ => ω.1.2 (Fin.last M)))
    let E₀ (x₀ : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k' : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, splitΩ.1.1.1 k' i * ((x₀.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * splitΩ.1.1.2 k' + Real.sqrt (1 - q) * x₀.2 k'))) +
      ∑ i : Fin (N + 1), ((x₀.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * splitΩ.1.2 i * Real.sqrt r
    let S_fn (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) (k' : Fin (M + 1)) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let S'_fn (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) (k' : Fin (M + 1)) : ℝ :=
      (1 / (2 * Real.sqrt s)) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let E_s (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
      (∑ k' : Fin (M + 1), u (S_fn x k')) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let α_sh (τ : Fin (N + 1) → ℤˣ) : (Fin (N + 1) ⊕ Unit) → ℝ :=
      Sum.elim (fun i => Real.sqrt s * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
        (fun _ => Real.sqrt (1 - s) * Real.sqrt q)
    let W_sh (τ : Fin (N + 1) → ℤˣ) : (Fin (N + 1) ⊕ Unit) → ℝ :=
      Sum.elim (fun i => (1 / (2 * Real.sqrt s)) * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
        (fun _ => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt q)
    let α_aux (_ : Fin (N + 1) → ℤˣ) : Unit → ℝ := fun _ => Real.sqrt (1 - s) * Real.sqrt (1 - q)
    let W_aux (_ : Fin (N + 1) → ℤˣ) : Unit → ℝ :=
      fun _ => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - q)
    (∫ σ : Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
        1 * (W_sh (σ ()).1.1 ⬝ᵥ splitΩ.2 + W_aux (σ ()).1.1 ⬝ᵥ (σ ()).2) *
          (∏ r_u : Unit, deriv u (α_sh (σ r_u).1.1 ⬝ᵥ splitΩ.2 + α_aux (σ r_u).1.1 ⬝ᵥ (σ r_u).2))
        ∂(Measure.pi fun _ : Unit => ((μ₀_base.tilted E₀).prod γ_aux).tilted
          (fun y => u (α_sh y.1.1 ⬝ᵥ splitΩ.2 + α_aux y.1.1 ⬝ᵥ y.2))) =
      ∫ x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        S'_fn x (Fin.last M) * deriv u (S_fn x (Fin.last M)) ∂(μ_s.tilted E_s)) ∧
    (∫ σ : Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
        ((((N : ℝ) + 1)⁻¹ * ∑ i,
            (((σ (some ())).1.1 i : ℤ) : ℝ) * (((σ none).1.1 i : ℤ) : ℝ)) - q) *
          deriv u
            (α_sh (σ (some ())).1.1 ⬝ᵥ splitΩ.2 + α_aux (σ (some ())).1.1 ⬝ᵥ (σ (some ())).2) *
          deriv u (α_sh (σ none).1.1 ⬝ᵥ splitΩ.2 + α_aux (σ none).1.1 ⬝ᵥ (σ none).2)
        ∂(Measure.pi fun _ : Option Unit => ((μ₀_base.tilted E₀).prod γ_aux).tilted
          (fun y => u (α_sh y.1.1 ⬝ᵥ splitΩ.2 + α_aux y.1.1 ⬝ᵥ y.2))) =
      ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
          deriv u (S_fn (σ 0) (Fin.last M)) * deriv u (S_fn (σ 1) (Fin.last M))
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted E_s)) := by
  intro μ_s μ₀_base γ_aux splitΩ E₀ S_fn S'_fn E_s α_sh W_sh α_aux W_aux
  let e_opt2 : Option Unit ≃ Fin 2 :=
    { toFun := fun o => match o with | some () => 0 | none => 1
      invFun := fun i => if i = 0 then some () else none
      left_inv := fun o => by cases o <;> simp
      right_inv := fun i => by fin_cases i <;> simp }
  let e_u : ℝ ≃ᵐ (Unit → ℝ) := (MeasurableEquiv.funUnique Unit ℝ).symm
  have hmp_u : MeasurePreserving ⇑e_u (gaussianReal 0 1) γ_aux :=
    (measurePreserving_funUnique (gaussianReal 0 1) Unit).symm
  let e_st : ((Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) ≃ᵐ
      ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) :=
    (interpStateLastSplit (N + 1) M).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e_u)
  have hmp_st : MeasurePreserving ⇑e_st μ_s (μ₀_base.prod γ_aux) :=
    ((MeasurePreserving.id μ₀_base).prod hmp_u).comp
      (measurePreserving_interpStateLastSplit (N + 1) M)
  have he_st_apply (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) :
      e_st x = ((x.1, Fin.init x.2), fun _ => x.2 (Fin.last M)) := by
    change (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e_u
      (interpStateLastSplit (N + 1) M x)) = _
    rw [interpStateLastSplit_apply]; rfl
  have hS_last_eq (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) :
      α_sh (e_st x).1.1 ⬝ᵥ splitΩ.2 + α_aux (e_st x).1.1 ⬝ᵥ (e_st x).2 =
      S_fn x (Fin.last M) := by
    rw [he_st_apply]
    dsimp only [α_sh, α_aux, splitΩ, S_fn]
    rw [sumElim_dotProduct_sumElim]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    have h1 : (∑ i : Fin (N + 1),
        Real.sqrt s * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((x.1 i : ℤ) : ℝ) *
          ω.1.1 (Fin.last M) i) =
      ∑ i : Fin (N + 1),
        Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ *
          (ω.1.1 (Fin.last M) i * ((x.1 i : ℤ) : ℝ))) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]; ring
  have hS'_last_eq (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) :
      W_sh (e_st x).1.1 ⬝ᵥ splitΩ.2 + W_aux (e_st x).1.1 ⬝ᵥ (e_st x).2 =
      S'_fn x (Fin.last M) := by
    rw [he_st_apply]
    dsimp only [W_sh, W_aux, splitΩ, S'_fn]
    rw [sumElim_dotProduct_sumElim]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    have h1 : (∑ i : Fin (N + 1),
        (1 / (2 * Real.sqrt s)) * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((x.1 i : ℤ) : ℝ) *
          ω.1.1 (Fin.last M) i) =
      ∑ i : Fin (N + 1),
        (1 / (2 * Real.sqrt s)) * ((Real.sqrt (N + 1 : ℕ))⁻¹ *
          (ω.1.1 (Fin.last M) i * ((x.1 i : ℤ) : ℝ))) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]; ring
  have htilted_st :
      (μ_s.tilted E_s).map e_st =
      ((μ₀_base.tilted E₀).prod γ_aux).tilted
        (fun y => u (α_sh y.1.1 ⬝ᵥ splitΩ.2 + α_aux y.1.1 ⬝ᵥ y.2)) := by
    rw [map_tilted_measurableEquiv e_st hmp_st]
    have hE₀_int : Integrable (fun x₀ => Real.exp (E₀ x₀)) μ₀_base :=
      integrable_exp_of_ae_le
        (measurable_interpEnergy_slice (L := N + 1) (M := M) hu.measurable s q r
          splitΩ.1).aemeasurable
        (ae_of_all _ (interpEnergy_le (fun x => hu.le x) s q r splitΩ.1))
    have hcomb : ((μ₀_base.tilted E₀).prod γ_aux).tilted
        (fun y => u (α_sh y.1.1 ⬝ᵥ splitΩ.2 + α_aux y.1.1 ⬝ᵥ y.2)) =
        (μ₀_base.prod γ_aux).tilted
          (fun y => E₀ y.1 + u (α_sh y.1.1 ⬝ᵥ splitΩ.2 + α_aux y.1.1 ⬝ᵥ y.2)) := by
      rw [← tilted_prod_comp_fst, tilted_tilted (hE₀_int.comp_fst γ_aux)]
      rfl
    rw [hcomb]
    congr 1; funext y
    obtain ⟨x, rfl⟩ := e_st.surjective y
    dsimp only [Function.comp_apply]
    rw [MeasurableEquiv.symm_apply_apply, hS_last_eq x, he_st_apply]
    dsimp only [E_s, E₀, splitΩ, S_fn]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.init_def]
    ring
  refine ⟨?_, ?_⟩
  · let g_L (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
      S'_fn x (Fin.last M) * deriv u (S_fn x (Fin.last M))
    have hg_Lm : Measurable g_L := by
      have hS_x : Measurable fun x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ) =>
          S_fn x (Fin.last M) := by dsimp only [S_fn]; fun_prop
      have hS'_x : Measurable fun x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ) =>
          S'_fn x (Fin.last M) := by dsimp only [S'_fn]; fun_prop
      exact hS'_x.mul ((measurable_deriv u).comp hS_x)
    let F_split_L (σ : Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) : ℝ :=
      1 * (W_sh (σ ()).1.1 ⬝ᵥ splitΩ.2 + W_aux (σ ()).1.1 ⬝ᵥ (σ ()).2) *
        (∏ r_u : Unit,
          deriv u (α_sh (σ r_u).1.1 ⬝ᵥ splitΩ.2 + α_aux (σ r_u).1.1 ⬝ᵥ (σ r_u).2))
    have ht2 : ∀ f_u : Unit → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        F_split_L (fun r_u => e_st (f_u r_u)) = g_L (f_u ()) := fun f_u => by
      dsimp only [F_split_L, g_L]
      simp only [Finset.univ_unique, Finset.prod_singleton, one_mul]
      rw [hS_last_eq (f_u ()), hS'_last_eq (f_u ())]
    have h_u :=
      (measurePreserving_funUnique (μ_s.tilted E_s) Unit).integral_comp_of_aestronglyMeasurable
        (g := g_L) hg_Lm.aestronglyMeasurable
    rw [← htilted_st, integral_pi_map_equiv (μ_s.tilted E_s) e_st F_split_L]
    exact (integral_congr_ae (ae_of_all _ ht2)).trans h_u
  · let G₂ (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
      ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
        deriv u (S_fn (σ 0) (Fin.last M)) * deriv u (S_fn (σ 1) (Fin.last M))
    have hG2_m : Measurable G₂ := by
      have hS_l (l : Fin 2) : Measurable fun σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ) =>
          S_fn (σ l) (Fin.last M) := by dsimp only [S_fn]; fun_prop
      have hR_2 : Measurable fun σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ) =>
          ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) := by
        refine ((Finset.measurable_sum _ fun i _ => ?_).const_mul _).sub_const _
        exact (measurable_units_cast.comp ((measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_pi_apply 0)))).mul
          (measurable_units_cast.comp ((measurable_pi_apply i).comp
            (measurable_fst.comp (measurable_pi_apply 1))))
      exact (hR_2.mul ((measurable_deriv u).comp (hS_l 0))).mul
        ((measurable_deriv u).comp (hS_l 1))
    let F_split_R (σ : Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ)) : ℝ :=
      ((((N : ℝ) + 1)⁻¹ * ∑ i,
          (((σ (some ())).1.1 i : ℤ) : ℝ) * (((σ none).1.1 i : ℤ) : ℝ)) - q) *
        deriv u
          (α_sh (σ (some ())).1.1 ⬝ᵥ splitΩ.2 + α_aux (σ (some ())).1.1 ⬝ᵥ (σ (some ())).2) *
        deriv u (α_sh (σ none).1.1 ⬝ᵥ splitΩ.2 + α_aux (σ none).1.1 ⬝ᵥ (σ none).2)
    let e_pi := MeasurableEquiv.piCongrLeft
      (fun _ : Fin 2 => (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) e_opt2
    have hmp_opt2 : MeasurePreserving ⇑e_pi
        (Measure.pi fun _ : Option Unit => μ_s.tilted E_s)
        (Measure.pi fun _ : Fin 2 => μ_s.tilted E_s) :=
      measurePreserving_piCongrLeft (fun _ : Fin 2 => μ_s.tilted E_s) e_opt2
    rw [← htilted_st, integral_pi_map_equiv (μ_s.tilted E_s) e_st F_split_R]
    refine (integral_congr_ae (ae_of_all _ fun τ_o => ?_)).trans
      (hmp_opt2.integral_comp_of_aestronglyMeasurable hG2_m.aestronglyMeasurable)
    have h0 : e_pi τ_o 0 = τ_o (some ()) := by
      change (Equiv.piCongrLeft (fun _ : Fin 2 => (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ))
        e_opt2 τ_o) 0 = _
      rw [Equiv.piCongrLeft_apply]; rfl
    have h1 : e_pi τ_o 1 = τ_o none := by
      change (Equiv.piCongrLeft (fun _ : Fin 2 => (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ))
        e_opt2 τ_o) 1 = _
      rw [Equiv.piCongrLeft_apply]; rfl
    dsimp only [F_split_R, G₂, Function.comp_apply]
    rw [h0, h1, hS_last_eq (τ_o (some ())), hS_last_eq (τ_o none),
      he_st_apply (τ_o (some ())), he_st_apply (τ_o none)]

private theorem integral_interpolating_field_deriv_ibp_pow_last
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (r a : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    let P_g := Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1)
    let S_fn (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) (k' : Fin (M + 1)) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let S'_fn (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) (k' : Fin (M + 1)) : ℝ :=
      (1 / (2 * Real.sqrt s)) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let E_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
      (∑ k' : Fin (M + 1), u (S_fn ω x k')) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let A (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
    ∫ ω, (∫ x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        S'_fn ω x (Fin.last M) * deriv u (S_fn ω x (Fin.last M))
        ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m ∂P =
      (1 / 2) * ∫ ω,
        (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
          ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
            deriv u (S_fn ω (σ 0) (Fin.last M)) * deriv u (S_fn ω (σ 1) (Fin.last M))
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
        ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m) ∂P := by
  intro P_g P_z P_z' P μ_s S_fn S'_fn E_s A
  let P₀ :=
    (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
    (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
  let μ₀_base := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)
  let E₀ (ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      (x₀ : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
    (∑ k' : Fin M, u (Real.sqrt s *
        ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω₀.1.1 k' i * ((x₀.1 i : ℤ) : ℝ)) +
      Real.sqrt (1 - s) * (Real.sqrt q * ω₀.1.2 k' + Real.sqrt (1 - q) * x₀.2 k'))) +
    ∑ i : Fin (N + 1), ((x₀.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω₀.2 i * Real.sqrt r
  let μ₀ (ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :=
    μ₀_base.tilted (E₀ ω₀)
  let A₀_fn (ω₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
    ((N : ℝ) + 1)⁻¹ * Real.log (∫ x₀, Real.exp (E₀ ω₀ x₀) ∂μ₀_base)
  let γ_sh := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
  let γ_aux := Measure.pi fun _ : Unit => gaussianReal 0 1
  let α_sh (τ : Fin (N + 1) → ℤˣ) : (Fin (N + 1) ⊕ Unit) → ℝ :=
    Sum.elim (fun i => Real.sqrt s * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
      (fun _ => Real.sqrt (1 - s) * Real.sqrt q)
  let W_sh (τ : Fin (N + 1) → ℤˣ) : (Fin (N + 1) ⊕ Unit) → ℝ :=
    Sum.elim (fun i => (1 / (2 * Real.sqrt s)) * (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
      (fun _ => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt q)
  let α_aux (_ : Fin (N + 1) → ℤˣ) : Unit → ℝ := fun _ => Real.sqrt (1 - s) * Real.sqrt (1 - q)
  let W_aux (_ : Fin (N + 1) → ℤˣ) : Unit → ℝ :=
    fun _ => -(1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - q)
  let Z_w (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
      ((Fin (N + 1) ⊕ Unit) → ℝ)) : ℝ :=
    ∫ y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
      Real.exp (u (α_sh y.1.1 ⬝ᵥ p.2 + α_aux y.1.1 ⬝ᵥ y.2)) ∂((μ₀ p.1).prod γ_aux)
  let A_sp (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
      ((Fin (N + 1) ⊕ Unit) → ℝ)) : ℝ :=
    A₀_fn p.1 + ((N : ℝ) + 1)⁻¹ * Real.log (Z_w p)
  obtain ⟨hIL_m, hIR_m⟩ :=
    measurable_interp_stein_split (N := N) (M := M) hu.measurable (fun x => hu.le x) q r s
  let I_L (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
      ((Fin (N + 1) ⊕ Unit) → ℝ)) : ℝ :=
    ∫ σ : Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
      1 * (W_sh (σ ()).1.1 ⬝ᵥ p.2 + W_aux (σ ()).1.1 ⬝ᵥ (σ ()).2) *
        (∏ r_u : Unit, deriv u (α_sh (σ r_u).1.1 ⬝ᵥ p.2 + α_aux (σ r_u).1.1 ⬝ᵥ (σ r_u).2))
      ∂(Measure.pi fun _ : Unit => ((μ₀ p.1).prod γ_aux).tilted
        (fun y => u (α_sh y.1.1 ⬝ᵥ p.2 + α_aux y.1.1 ⬝ᵥ y.2)))
  let I_R (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
      ((Fin (N + 1) ⊕ Unit) → ℝ)) : ℝ :=
    ∫ σ : Option Unit → ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ),
      ((((N : ℝ) + 1)⁻¹ * ∑ i,
          (((σ (some ())).1.1 i : ℤ) : ℝ) * (((σ none).1.1 i : ℤ) : ℝ)) - q) *
        deriv u (α_sh (σ (some ())).1.1 ⬝ᵥ p.2 + α_aux (σ (some ())).1.1 ⬝ᵥ (σ (some ())).2) *
        deriv u (α_sh (σ none).1.1 ⬝ᵥ p.2 + α_aux (σ none).1.1 ⬝ᵥ (σ none).2)
      ∂(Measure.pi fun _ : Option Unit => ((μ₀ p.1).prod γ_aux).tilted
        (fun y => u (α_sh y.1.1 ⬝ᵥ p.2 + α_aux y.1.1 ⬝ᵥ y.2)))
  let splitΩ (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :
      (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        ((Fin (N + 1) ⊕ Unit) → ℝ) :=
    (((Fin.init ω.1.1, Fin.init ω.1.2), ω.2),
      Sum.elim (ω.1.1 (Fin.last M)) (fun _ => ω.1.2 (Fin.last M)))
  have hmp_dis := measurePreserving_interpConstraintDisorder_lastSplit (N + 1) M
  have hA_split (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :
      A_sp (splitΩ ω) = A ω := by
    dsimp only [A_sp, A₀_fn, Z_w, A, splitΩ, μ₀]
    rw [log_interpPartition_last_split_eq hu.measurable (fun x => hu.le x) s q r ω, mul_add]
  let inv_splitΩ
      (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        ((Fin (N + 1) ⊕ Unit) → ℝ)) :
      ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ) :=
    ((Fin.snoc p.1.1.1 (fun i => p.2 (Sum.inl i)), Fin.snoc p.1.1.2 (p.2 (Sum.inr ()))), p.1.2)
  have hinv_m : Measurable inv_splitΩ := by
    refine ((measurable_pi_iff.2 fun k => ?_).prodMk (measurable_pi_iff.2 fun k => ?_)).prodMk
      (measurable_snd.comp measurable_fst)
    · refine Fin.lastCases ?_ (fun k₀ => ?_) k
      · simp only [Fin.snoc_last]
        exact measurable_pi_iff.2 fun i => (measurable_pi_apply (Sum.inl i)).comp measurable_snd
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply k₀).comp
          (measurable_fst.comp (measurable_fst.comp measurable_fst))
    · refine Fin.lastCases ?_ (fun k₀ => ?_) k
      · simp only [Fin.snoc_last]
        exact (measurable_pi_apply (Sum.inr ())).comp measurable_snd
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply k₀).comp
          (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hsplit_inv (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
      ((Fin (N + 1) ⊕ Unit) → ℝ)) : splitΩ (inv_splitΩ p) = p := by
    rcases p with ⟨⟨⟨g₀, z₀⟩, z'⟩, w⟩
    dsimp only [splitΩ, inv_splitΩ]
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) rfl) ?_
    · exact @Fin.init_snoc M (fun _ => Fin (N + 1) → ℝ) (fun i => w (Sum.inl i)) g₀
    · exact @Fin.init_snoc M (fun _ => ℝ) (w (Sum.inr ())) z₀
    · ext idx; rcases idx with i | ⟨⟩ <;> simp
  have hAsp_m : Measurable A_sp := by
    obtain ⟨hm_log₁, -⟩ := measurable_and_abs_log_interpPartition_le (N := N) (M := M + 1)
      hu.measurable hu.abs_le q r hs.1.le
    have hAm : Measurable A := hm_log₁.const_mul _
    have heq_Asp : A_sp = A ∘ inv_splitΩ := by
      funext p; dsimp only [Function.comp_apply]; rw [← hA_split (inv_splitΩ p), hsplit_inv p]
    rw [heq_Asp]
    exact hAm.comp hinv_m
  let J_L (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
      ((Fin (N + 1) ⊕ Unit) → ℝ)) : ℝ :=
    I_L p * (A_sp p - a) ^ m
  let J_R (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
      ((Fin (N + 1) ⊕ Unit) → ℝ)) : ℝ :=
    I_R p * ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A_sp p - a) ^ (m - 1) - (A_sp p - a) ^ m)
  have hJL_m : Measurable J_L := hIL_m.mul ((hAsp_m.sub_const a).pow_const m)
  have hJR_m : Measurable J_R :=
    hIR_m.mul ((((hAsp_m.sub_const a).pow_const (m - 1)).const_mul _).sub
      ((hAsp_m.sub_const a).pow_const m))
  have hA_mem (p_exp : ℕ) : MemLp (fun ω => A ω - a) ((p_exp : ℕ) : ℝ≥0) P :=
    (memLp_interp_log_partition_and_deriv (N := N) (M := M + 1) hu.measurable hu.abs_le (D₁ := D₁)
      q r a 1 hs.1.le ((p_exp : ℕ) : ℝ≥0)).2.2
  have hJL_int : Integrable J_L (P₀.prod γ_sh) := by
    rw [← hmp_dis.integrable_comp hJL_m.aestronglyMeasurable]
    have hJL_pull : J_L ∘ splitΩ = fun ω =>
        (∫ x, S'_fn ω x (Fin.last M) * deriv u (S_fn ω x (Fin.last M))
          ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m := by
      funext ω
      obtain ⟨hid1, -⟩ := interp_stein_pow_split_identities hu q r s ω
      dsimp only [Function.comp_apply, J_L]
      rw [hA_split ω]
      exact congrArg (· * (A ω - a) ^ m) hid1
    rw [hJL_pull]
    exact MemLp.integrable_mul_pow
      (memLp_two_interp_field_deriv_gibbs (N := N) (M := M + 1) hu q r s (Fin.last M))
      m (hA_mem (2 * m))
  have hJR_int : Integrable J_R (P₀.prod γ_sh) := by
    rw [← hmp_dis.integrable_comp hJR_m.aestronglyMeasurable]
    have hIR_bd (p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
        ((Fin (N + 1) ⊕ Unit) → ℝ)) : |I_R p| ≤ 2 * |D₁| ^ 2 := by
      have hμ₀_p : IsProbabilityMeasure (μ₀ p.1) :=
        isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu.measurable
          (fun x => hu.le x) s q r p.1
      have hVp_m : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
          u (α_sh y.1.1 ⬝ᵥ p.2 + α_aux y.1.1 ⬝ᵥ y.2) := by
        have ha1 : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
            α_sh y.1.1 ⬝ᵥ p.2 :=
          Finset.measurable_sum _ fun idx _ =>
            ((measurable_of_finite fun τ => α_sh τ idx).comp
              (measurable_fst.comp measurable_fst)).mul_const _
        have ha2 : Measurable fun y : ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) × (Unit → ℝ) =>
            α_aux y.1.1 ⬝ᵥ y.2 := by
          simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
          exact measurable_const.mul ((measurable_pi_apply ()).comp measurable_snd)
        exact hu.measurable.comp (ha1.add ha2)
      have hprob_p : IsProbabilityMeasure
          (((μ₀ p.1).prod γ_aux).tilted
            fun y => u (α_sh y.1.1 ⬝ᵥ p.2 + α_aux y.1.1 ⬝ᵥ y.2)) :=
        isProbabilityMeasure_tilted_of_ae_le hVp_m.aemeasurable (ae_of_all _ fun _ => hu.le _)
      exact abs_integral_le_of_forall_abs_le _ fun σ => by
        rw [abs_mul, abs_mul, sq]
        have hd_ov := abs_spin_overlap_sub_le_two hq (σ (some ())).1.1 (σ none).1.1
        calc _ ≤ 2 * |D₁| * |D₁| :=
              mul_le_mul (mul_le_mul hd_ov (hu.abs_deriv_le_abs _)
                (abs_nonneg _) zero_le_two) (hu.abs_deriv_le_abs _)
                (abs_nonneg _) (by positivity)
          _ = 2 * (|D₁| * |D₁|) := by ring
    have hIR_pull_L2 : MemLp (fun ω => I_R (splitΩ ω)) 2 P :=
      (MemLp.of_bound hIR_m.aestronglyMeasurable (2 * |D₁| ^ 2)
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hIR_bd p)).comp_measurePreserving
        hmp_dis
    have hJR_pull : J_R ∘ splitΩ = fun ω =>
        (I_R (splitΩ ω) * ((m : ℝ) * ((N : ℝ) + 1)⁻¹)) * (A ω - a) ^ (m - 1) -
          I_R (splitΩ ω) * (A ω - a) ^ m := by
      funext ω; dsimp only [Function.comp_apply, J_R]; rw [hA_split ω]; ring
    rw [hJR_pull]
    exact (MemLp.integrable_mul_pow (hIR_pull_L2.mul_const _) (m - 1)
      (hA_mem (2 * (m - 1)))).sub
      (MemLp.integrable_mul_pow hIR_pull_L2 m (hA_mem (2 * m)))
  have hlhs_eq : (∫ ω, (∫ x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
      S'_fn ω x (Fin.last M) * deriv u (S_fn ω x (Fin.last M)) ∂(μ_s.tilted (E_s ω))) *
      (A ω - a) ^ m ∂P) = ∫ p, J_L p ∂(P₀.prod γ_sh) := by
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
      (hmp_dis.integral_comp_of_aestronglyMeasurable hJL_m.aestronglyMeasurable)
    obtain ⟨hid1, -⟩ := interp_stein_pow_split_identities hu q r s ω
    dsimp only [Function.comp_apply, J_L]
    rw [hA_split ω]
    exact congrArg (· * (A ω - a) ^ m) hid1.symm
  have hrhs_eq : (∫ ω, (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
      ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
        deriv u (S_fn ω (σ 0) (Fin.last M)) * deriv u (S_fn ω (σ 1) (Fin.last M))
      ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
      ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m) ∂P) =
      ∫ p, J_R p ∂(P₀.prod γ_sh) := by
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
      (hmp_dis.integral_comp_of_aestronglyMeasurable hJR_m.aestronglyMeasurable)
    obtain ⟨-, hid2⟩ := interp_stein_pow_split_identities hu q r s ω
    dsimp only [Function.comp_apply, J_R]
    rw [hA_split ω]
    exact congrArg (· * ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m))
      hid2.symm
  rw [hlhs_eq, hrhs_eq, integral_prod J_L hJL_int, integral_prod J_R hJR_int,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω₀ =>
    interp_field_deriv_pow_stein_fixed_disorder (N := N) (M := M) hu hq r a hs m ω₀)

private lemma interpPartition_constraintSwap_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u)
    (q r s : ℝ) (k₁ k₂ : Fin M)
    (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_s (ω' : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k' : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω'.1.1 k' i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω'.1.2 k' + Real.sqrt (1 - q) * x.2 k'))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω'.2 i * Real.sqrt r
    ∫ x, Real.exp (E_s (interpConstraintDisorderSwap k₁ k₂ ω) x) ∂μ_s =
      ∫ x, Real.exp (E_s ω x) ∂μ_s := by
  intro μ_s E_s
  have hEm := measurable_interpEnergy_slice (L := N + 1) (M := M) hu s q r ω
  have hmp := measurePreserving_interpConstraintStateSwap (L := N + 1) k₁ k₂
  have hcomp :
      (fun x => Real.exp (E_s (interpConstraintDisorderSwap k₁ k₂ ω) x)) =
      (fun x => Real.exp (E_s ω x)) ∘ ⇑(interpConstraintStateSwap k₁ k₂) := by
    funext x
    dsimp only [Function.comp_apply]
    congr 1
    rw [interpConstraintStateSwap_apply]
    dsimp only [E_s, interpConstraintDisorderSwap]
    congr 1
    rw [← Equiv.sum_comp (Equiv.swap k₁ k₂)]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp
  rw [hcomp]
  exact hmp.integral_comp_of_aestronglyMeasurable
    (Real.measurable_exp.comp hEm).aestronglyMeasurable

/-- **Integration by parts in the Gaussians of one constraint `k`:** the term of the constraint in
the derivative of the centered power is an average of `(R₁₂ - q) u'(S_k¹) u'(S_k²)`. -/
theorem integral_interpolating_field_deriv_ibp_pow
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (r a : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) (k : Fin M) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k' : Fin M) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let S'_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k' : Fin M) : ℝ :=
      (1 / (2 * Real.sqrt s)) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k' : Fin M, u (S_fn ω x k')) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
    ∫ ω, (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        S'_fn ω x k * deriv u (S_fn ω x k) ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m ∂P =
      (1 / 2) * ∫ ω,
        (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
            deriv u (S_fn ω (σ 0) k) * deriv u (S_fn ω (σ 1) k)
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
        ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m) ∂P := by
  rcases M with _ | M
  · exact Fin.elim0 k
  intro P_g P_z P_z' P μ_s S_fn S'_fn E_s A
  have hEm_joint := measurable_interpEnergy_joint (L := N + 1) (M := M + 1) hu.measurable s q r
  obtain ⟨hm_log, -⟩ := measurable_and_abs_log_interpPartition_le (N := N) (M := M + 1)
    hu.measurable hu.abs_le q r hs.1.le
  have hAm : Measurable A := hm_log.const_mul _
  have hA_sw (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :
      A (interpConstraintDisorderSwap k (Fin.last M) ω) = A ω := by
    dsimp only [A]
    rw [interpPartition_constraintSwap_eq hu.measurable q r s k (Fin.last M) ω]
  have htilted_swap
      (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :
      μ_s.tilted (E_s (interpConstraintDisorderSwap k (Fin.last M) ω)) =
      (μ_s.tilted (E_s ω)).map (interpConstraintStateSwap k (Fin.last M)) := by
    rw [map_tilted_measurableEquiv (interpConstraintStateSwap k (Fin.last M))
      (measurePreserving_interpConstraintStateSwap k (Fin.last M))]
    congr 1; funext x
    dsimp only [Function.comp_apply]
    rw [interpConstraintStateSwap_symm_apply]
    dsimp only [E_s, S_fn, interpConstraintDisorderSwap]
    congr 1
    rw [← Equiv.sum_comp (Equiv.swap k (Fin.last M))]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp
  have hmp := measurePreserving_interpConstraintDisorderSwap (L := N + 1) k (Fin.last M)
  have hlhs_sw :
      ∫ ω, (∫ x, S'_fn ω x k * deriv u (S_fn ω x k) ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m ∂P =
      ∫ ω, (∫ x, S'_fn ω x (Fin.last M) * deriv u (S_fn ω x (Fin.last M))
        ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m ∂P := by
    let Φ_l (k' : Fin (M + 1))
        (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      (∫ x, S'_fn ω x k' * deriv u (S_fn ω x k') ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m
    have hΦ_m : Measurable (Φ_l (Fin.last M)) :=
      (measurable_integral_tilted_dep hEm_joint
        ((measurable_interpFieldDeriv_joint (L := N + 1) (M := M + 1) s q (Fin.last M)).mul
          ((measurable_deriv u).comp
            (measurable_interpField_joint (L := N + 1) (M := M + 1) s q (Fin.last M))))).mul
        ((hAm.sub_const a).pow_const m)
    have hpt_sw (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :
        Φ_l (Fin.last M) (interpConstraintDisorderSwap k (Fin.last M) ω) = Φ_l k ω := by
      dsimp only [Φ_l]
      rw [hA_sw ω, htilted_swap ω, integral_map_equiv]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [Function.comp_apply, S_fn, S'_fn, interpConstraintDisorderSwap]
      simp [interpConstraintStateSwap_apply]
    exact (integral_congr_ae (ae_of_all _ fun ω => (hpt_sw ω).symm)).trans
      (hmp.integral_comp_of_aestronglyMeasurable hΦ_m.aestronglyMeasurable)
  have hrhs_sw :
      ∫ ω, (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
          deriv u (S_fn ω (σ 0) k) * deriv u (S_fn ω (σ 1) k)
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
        ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m) ∂P =
      ∫ ω, (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
          deriv u (S_fn ω (σ 0) (Fin.last M)) * deriv u (S_fn ω (σ 1) (Fin.last M))
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
        ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m) ∂P := by
    let Ψ_r (k' : Fin (M + 1))
        (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
          deriv u (S_fn ω (σ 0) k') * deriv u (S_fn ω (σ 1) k')
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
      ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m)
    have hΨ_m : Measurable (Ψ_r (Fin.last M)) := by
      have hS_l (l : Fin 2) : Measurable fun p :
          (((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) ×
            (Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) => S_fn p.1 (p.2 l) (Fin.last M) :=
        measurable_interpField_replica_joint (L := N + 1) (M := M + 1) s q (Fin.last M) l
      have hR_m : Measurable fun p :
          (((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) ×
            (Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) =>
          (((N : ℝ) + 1)⁻¹ * ∑ i, ((((p.2 0).1 i : ℤ) : ℝ) * (((p.2 1).1 i : ℤ) : ℝ))) - q := by
        refine ((Finset.measurable_sum _ fun i _ => ?_).const_mul _).sub_const _
        exact (measurable_units_cast.comp ((measurable_pi_apply i).comp
            (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)))).mul
          (measurable_units_cast.comp ((measurable_pi_apply i).comp
            (measurable_fst.comp ((measurable_pi_apply 1).comp measurable_snd))))
      let G_last
          (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
          (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
        ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
          deriv u (S_fn ω (σ 0) (Fin.last M)) * deriv u (S_fn ω (σ 1) (Fin.last M))
      have hGm : Measurable fun p :
          (((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) ×
            (Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) => G_last p.1 p.2 :=
        (hR_m.mul ((measurable_deriv u).comp (hS_l 0))).mul
          ((measurable_deriv u).comp (hS_l 1))
      have h1 := measurable_integral_pi_tilted (μ := μ_s) (E := E_s) (G := G_last) hEm_joint hGm
      exact h1.mul ((((hAm.sub_const a).pow_const (m - 1)).const_mul _).sub
        ((hAm.sub_const a).pow_const m))
    have hpt_sw (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ)) :
        Ψ_r (Fin.last M) (interpConstraintDisorderSwap k (Fin.last M) ω) = Ψ_r k ω := by
      dsimp only [Ψ_r]
      rw [hA_sw ω, htilted_swap ω,
        integral_pi_map_equiv (μ_s.tilted (E_s ω)) (interpConstraintStateSwap k (Fin.last M))]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      dsimp only [S_fn, interpConstraintDisorderSwap]
      simp [interpConstraintStateSwap_apply]
    exact (integral_congr_ae (ae_of_all _ fun ω => (hpt_sw ω).symm)).trans
      (hmp.integral_comp_of_aestronglyMeasurable hΨ_m.aestronglyMeasurable)
  rw [hlhs_sw, hrhs_sw]
  exact integral_interpolating_field_deriv_ibp_pow_last hu hq r a hs m

end SpinGlasses

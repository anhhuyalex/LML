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
  energy; a case of `integrable_and_integral_interp_fieldDeriv_mul_comp_log_ibp`.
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

/-! ### The integration by parts for one constraint -/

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
  intro P_g P_z P_z' P μ_s S_fn S'_fn E_s A
  have hd := hasDerivAt_inv_mul_sub_pow ((N : ℝ) + 1) a m
  have hint {X : InterpDisorder N M → ℝ} (hX : MemLp X 2 (interpDisorderLaw N M)) (p : ℕ) :=
    integrable_mul_interp_log_partition_pow hu.measurable hu.abs_le q r a hs.1.le hX p
  have h := (integrable_and_integral_interp_fieldDeriv_mul_comp_log_ibp (N := N)
    (hu.toField (M := M)) hq r hs k (g := fun t => (((N : ℝ) + 1)⁻¹ * t - a) ^ m)
    (fun t => (hd t).differentiableAt)
    (fun j => hint (memLp_interpQuenchedCoord N M k j 2) m)
    (by simpa only [one_mul] using hint (memLp_const 1) m)
    (by simpa only [(hd _).deriv] using
      hint (memLp_const ((m : ℝ) * ((N : ℝ) + 1)⁻¹)) (m - 1))).2
  simp only [(hd _).deriv, interpFieldDeriv_def, S'_fn, S_fn, div_eq_inv_mul, mul_one] at h ⊢
  exact h

end SpinGlasses

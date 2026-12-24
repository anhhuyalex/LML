/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSqBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallBackward
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaExpMomentTail
public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityFullDisorder
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityTails

/-!
# The Shcherbina--Tirozzi model: Grönwall comparison along `ν_{t,v}`

This file formalizes Eq. (3.105) and Lemma 3.2.9 (Eq. (3.106)) of Talagrand, *Spin Glasses: A
Challenge for Mathematicians*, Vol. I, Section 3.2.

Along the auxiliary cavity path `ν_{t,v}` (`t, v ∈ [0, 1]`), for any measurable spin observable `f`
of polynomial growth whose second moment satisfies `ν_{t,s}(f²) ≤ A²` for all `s ∈ [0, 1]`:
* Eq. (3.105): `v ↦ ν_{t,v}(f)` is differentiable on `(0, 1)` with
  `|d/dv ν_{t,v}(f)| ≤ K (ν_{t,v}(|f|) + exp (-(N + 1)) A)`.
* Lemma 3.2.9 (Eq. (3.106)): if `f ≥ 0`, then
  `ν_{t,v}(f) ≤ K (ν_t(f) + exp (-(N + 1)) A)` for all `v ∈ [0, 1]`.

## Main declarations

* `SpinGlasses.exists_hasDerivAt_shcherbinaTirozziAuxCavity_abs_le_add_exp`: Eq. (3.105).
* `SpinGlasses.exists_shcherbinaTirozziAuxCavity_le_add_exp`: Lemma 3.2.9 (Eq. (3.106)).
* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_overlap_pow_four_le`: transfer of fourth
  moments from `ν_t` to `ν_{t,v}` for an overlap around a bounded center.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal Topology RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- One term of the derivative bound in Lemma 3.2.8: Eqs. (3.97) and (3.104) for the overlap whose
last term carries the factor `t`, and the split of the average at a fixed level of the overlap
deviation. -/
private theorem exists_integral_shcherbinaTirozziAuxCavity_mul_truncated_overlap_le
    {R_rep : Type*} [Fintype R_rep] [DecidableEq R_rep]
    (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      {f : (R_rep → ℝ^(N + 1)) → ℝ} {C : ℝ} {m : ℕ} {A v : ℝ} (a b : Option (Option R_rep)),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      Measurable f → (∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) →
      0 ≤ A → v ∈ Icc (0 : ℝ) 1 →
      (∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ, f (fun l => (σ l).1) ^ 2
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤ A ^ 2) →
      ∫ w, ∫ σ : Option (Option R_rep) → ℝ^(N + 1) × ℝ,
          |f fun l => (σ (some (some l))).1| *
            |cavOverlap[N, t, (σ a).1, (σ b).1] - if a = b then ρ else q|
          ∂(Measure.pi fun _ : Option (Option R_rep) =>
            shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) ∂auxLaw[N, M, r] ≤
        K * ((∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ, |f fun l => (σ l).1|
            ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
            ∂auxLaw[N, M, r]) +
          Real.exp (-((N : ℝ) + 1)) * A) := by
  obtain ⟨K, hK, hov⟩ := exists_shcherbinaTirozziAuxCavity_contracted_overlap_tails_and_moments
    κ₀ h₀ D Q R R_diff hκ₀
  refine ⟨max K (Real.sqrt (Real.sqrt K)), lt_max_of_lt_left hK, fun N M κ h t q ρ rBar r u f C m A
    v a b hκ hh ht0 ht1 hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD hf hfb hA hv
    hA2 => ?_⟩
  have hκ0 := hκ₀.trans_le hκ
  obtain ⟨T, hTm, hT, hTi⟩ := exists_contraction_inner_eq_truncated N ht0 ht1
  obtain ⟨hXm, hSi, hS, h4i, h4, -⟩ := hov N M κ h t v q ρ rBar r u D a b hTm hT hκ hh ht0 ht1
    hv.1 hv.2 hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD
  simp only [hTi] at hXm hSi hS h4i h4
  obtain ⟨hprob, hsi, hν⟩ := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := Option (Option R_rep)) (N := N) (M := M) (h := h) hκ0 hrr ht0 ht1
    hu1.continuous.measurable hu0 (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκ0 (by linarith))
    (r := r) (v := v) (q := q) (ρ := ρ)
  have (w : AuxDis[N, M]) : IsProbabilityMeasure
      (shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) := hprob w
  have hint {g : (R_rep → ℝ^(N + 1)) → ℝ} (hg : Measurable g) {C' : ℝ} {m' : ℕ}
      (hgb : ∀ σ, |g σ| ≤ C' * ∏ l, (1 + ‖σ l‖) ^ m') : Integrable (fun w =>
        ∫ σ, g (fun l => (σ l).1) ∂(Measure.pi fun _ : R_rep =>
          shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) auxLaw[N, M, r] := by
    simpa only [Finset.prod_const_one, mul_one] using
      (integrable_and_integral_shcherbinaTirozziAuxCavity_eq_shared (N := N) (M := M) (h := h) hκ0
        r hrr ht0 ht1 hv q ρ hu1 hu0 hD (ψ := fun _ _ => 1) (fun _ => measurable_const) (M₀ := 1)
        (by simp) hg hgb).1
  have hF (w) := memLp_two_and_integral_pi_abs_comp_injective
    (shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
    ((Option.some_injective _).comp (Option.some_injective R_rep)) measurable_fst
    (by positivity : 0 < κ⁻¹ + 1) (hsi w) hf hfb
  have h1 := hint (g := fun σ => |f σ|) (continuous_abs.measurable.comp hf)
    (by simpa only [abs_abs] using hfb)
  have h2 := hint (hf.pow_const 2) (C' := C ^ 2) (m' := m * 2) fun σ => by
    simpa only [abs_pow, mul_pow, ← Finset.prod_pow, ← pow_mul] using
      pow_le_pow_left₀ (abs_nonneg _) (hfb σ) 2
  have h := (integral_integral_mul_le_add_indicator_tail (P := auxLaw[N, M, r])
    (μ := fun w => Measure.pi fun _ : Option (Option R_rep) =>
      shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (continuous_abs.measurable.comp
      (hf.comp (by fun_prop))) (continuous_abs.measurable.comp (by fun_prop))
    (fun w => (hF w).1) (fun w => hXm w 4) hK.le hK.le
    (Real.exp_pos (-((N : ℝ) + 1))).le hA (fun hY => (hν _ hY).aestronglyMeasurable)
    (h1.congr (ae_of_all _ fun w => (hF w).2.1.symm))
    (h2.congr (ae_of_all _ fun w => (hF w).2.2.symm))
    ((integral_congr_ae (ae_of_all _ fun w => (hF w).2.2)).trans_le hA2) h4i h4 hSi
    (hS.trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring))).2
  refine h.trans ((integral_congr_ae (ae_of_all _ fun w => (hF w).2.1)) ▸ ?_)
  rw [mul_add, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun _ =>
    integral_nonneg fun _ => abs_nonneg _)) (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (Real.exp_pos _).le hA))

/-- **Eq. (3.105):** along `ν_{t,v}`, for any measurable spin observable `f` of polynomial growth
with `ν_{t,v₀}(f²) ≤ A²` (`0 ≤ A`), `v ↦ ν_{t,v}(f)` has a derivative `D` at `v₀ ∈ (0, 1)`
satisfying `|D| ≤ K * (ν_{t,v₀}(|f|) + exp (-(N + 1)) * A)`, where `K > 0` depends only on `|R|`,
`κ₀`, `h₀`, `D`, `Q`, `R`, `R_diff`.

Note: only `ν_{t,v₀}(f²) ≤ A²` at the point `v₀` is needed (not the supremum over all `v`), and
`D₂ = D` is used so the derivative bound on `u''` enters only via `D`. -/
theorem exists_hasDerivAt_shcherbinaTirozziAuxCavity_abs_le_add_exp
    {R_rep : Type*} [Fintype R_rep]
    (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      {f : (R_rep → ℝ^(N + 1)) → ℝ} {C : ℝ} {m : ℕ} {A v₀ : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      Measurable f → (∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) →
      0 ≤ A → v₀ ∈ Ioo (0 : ℝ) 1 →
      (∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ, f (fun l => (σ l).1) ^ 2
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v₀ q ρ u w)
          ∂auxLaw[N, M, r] ≤ A ^ 2) →
      ∃ D_val : ℝ, HasDerivAt
          (fun v => ∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ, f (fun l => (σ l).1)
            ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
            ∂auxLaw[N, M, r]) D_val v₀ ∧
        |D_val| ≤ K * ((∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ, |f (fun l => (σ l).1)|
            ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v₀ q ρ u w)
            ∂auxLaw[N, M, r]) +
          Real.exp (-((N : ℝ) + 1)) * A) := by
  classical
  obtain ⟨K, hK, hpair⟩ := exists_integral_shcherbinaTirozziAuxCavity_mul_truncated_overlap_le
    (R_rep := R_rep) κ₀ h₀ D Q R R_diff hκ₀
  let n : ℝ := Fintype.card R_rep
  refine ⟨(n + 1) ^ 2 * (1 + 1 + 0 + 0 + |D| + |D|) ^ (Fintype.card R_rep + 2) *
    ((n + 2) ^ 2 * K), by positivity, fun N M κ h t q ρ rBar r u f C m A v₀ hκ hh ht0 ht1 hq0 hqρ
    hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD hf hfb hA hv₀ hA2 => ?_⟩
  obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_integral_shcherbinaTirozziAuxCavity_abs_le (N := N)
    (M := M) (h := h) (hκ₀.trans_le hκ) r hrr ht0 ht1 hq0 hqρ hu1 hu2 hu0 hD hD₂
    (ψ := fun _ _ => 1) (fun _ => differentiable_const 1) (fun _ => by simp) (M₀ := 1) (M₁ := 0)
    (M₂ := 0) (by simp) (by simp) (by simp) hf hfb hv₀ fun a b =>
      hpair N M κ h t q ρ rBar r u a b hκ hh ht0 ht1 hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1
        hu2 hD hD₂ huD hf hfb hA (Ioo_subset_Icc_self hv₀) hA2
  simp only [Finset.prod_const_one, mul_one, abs_one, abs_zero] at hd hdb
  exact ⟨d, hd, hdb.trans_eq (by ring)⟩

/-- **Talagrand, Lemma 3.2.9 (Eq. (3.106)):** for any nonnegative measurable spin observable `f` of
polynomial growth with `ν_{t,s}(f²) ≤ A²` for all `s ∈ [0, 1]` (`0 ≤ A`), and every `v ∈ [0, 1]`,
`ν_{t,v}(f) ≤ K * (ν_t(f) + exp (-(N + 1)) * A)`,
where `K > 0` depends only on `|R|`, `κ₀`, `h₀`, `D`, `Q`, `R`, `R_diff`. -/
theorem exists_shcherbinaTirozziAuxCavity_le_add_exp
    {R_rep : Type*} [Fintype R_rep]
    (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      {f : (R_rep → ℝ^(N + 1)) → ℝ} {C : ℝ} {m : ℕ} {A v : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      Measurable f → (∀ σ, 0 ≤ f σ) → (∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) →
      0 ≤ A → v ∈ Icc (0 : ℝ) 1 →
      (∀ s ∈ Icc (0 : ℝ) 1,
        ∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ, f (fun l => (σ l).1) ^ 2
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)
          ∂auxLaw[N, M, r] ≤ A ^ 2) →
      ∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ, f (fun l => (σ l).1)
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤
        K * ((∫ d, ∫ a : R_rep → ℝ^(N + 1), f a
            ∂(Measure.pi fun _ : R_rep => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d])
              ∂cavLaw[N, M + 1, r]) +
          Real.exp (-((N : ℝ) + 1)) * A) := by
  classical
  obtain ⟨K₀, hK₀_pos, h3105⟩ :=
    exists_hasDerivAt_shcherbinaTirozziAuxCavity_abs_le_add_exp (R_rep := R_rep)
      κ₀ h₀ D Q R R_diff hκ₀
  set K : ℝ := Real.exp (K₀ + 1) * max 1 K₀
  have hK_pos : 0 < K := mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨K, hK_pos, fun N M κ h t q ρ rBar r u f C m A v hκ hh ht0 ht1 hq0 hqρ hρQ hrr hrR
    hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD hf hf0 hfb hA hv
    hF2_all => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  let ψ (s : ℝ) := ∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ, f (fun l => (σ l).1)
    ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w) ∂auxLaw[N, M, r]
  have hcont : ContinuousOn ψ (Icc 0 1) := by
    simpa only [Finset.prod_const_one, mul_one] using
      continuousOn_integral_shcherbinaTirozziAuxCavity (N := N) (M := M) (h := h) hκ0 r hrr ht0 ht1
        q ρ hu1 hu0 hD (ψ := fun _ _ => 1) (fun _ => continuous_const) (M₀ := 1) (by simp) hf hfb
  have hψ0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ψ s := fun s _ =>
    integral_nonneg fun _ => integral_nonneg fun _ => hf0 _
  -- Derivative lower bound on `(0, 1)` from Eq. (3.105)
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt ψ d s ∧
      -(K₀ * ψ s + K₀ * (Real.exp (-((N : ℝ) + 1)) * A)) ≤ d := by
    intro s hs
    obtain ⟨d, hd, hdb⟩ := h3105 N M κ h t q ρ rBar r u hκ hh ht0 ht1 hq0 hqρ hρQ hrr hrR
      hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD hf hfb hA hs (hF2_all s (Ioo_subset_Icc_self hs))
    simp only [abs_of_nonneg (hf0 _)] at hdb
    exact ⟨d, hd, by rw [← mul_add]; exact (abs_le.1 hdb).1⟩
  -- Apply backward Grönwall (Lemma A.13.1) and identify `ψ 1 = ν_t(f)`
  have hgron := le_exp_mul_add_endpoint_of_exists_hasDerivAt_Ioo hK₀_pos.le
    (mul_nonneg hK₀_pos.le (mul_nonneg (Real.exp_pos _).le hA)) hcont hψ0 hderiv hv
  have hψ1 : ψ 1 = ∫ d, ∫ a : R_rep → ℝ^(N + 1), f a
      ∂(Measure.pi fun _ : R_rep => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d])
        ∂cavLaw[N, M + 1, r] :=
    integral_pi_shcherbinaTirozziAuxCavity_one κ h r rBar t q ρ u f
  rw [hψ1] at hgron
  have h1_nn : 0 ≤ ∫ d, ∫ a : R_rep → ℝ^(N + 1), f a
      ∂(Measure.pi fun _ : R_rep => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d])
        ∂cavLaw[N, M + 1, r] :=
    integral_nonneg fun _ => integral_nonneg fun _ => hf0 _
  have h2_nn : 0 ≤ Real.exp (-((N : ℝ) + 1)) * A := mul_nonneg (Real.exp_pos _).le hA
  refine hgron.trans ?_
  dsimp only [K]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left h1_nn (le_max_left 1 K₀))
    (mul_le_mul_of_nonneg_right (le_max_right 1 K₀) h2_nn)

/-- The fourth moment of an overlap about any bounded center along `ν_{t,v}` is controlled by
the fourth moment at `v = 1` plus a size error of order `(N + 1)⁻⁴`. This is the
application of Lemma 3.2.9 to a fourth power in the proof of Lemma 3.2.11. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_overlap_pow_four_le
    {R_rep : Type*} [Fintype R_rep] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (a b : R_rep) (c : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M ≤ 10 * (N + 1) → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 → |c| ≤ C →
      let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
          (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ
      let S (s : ℝ) (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :=
        Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let G (s : ℝ) (w : AuxDis[N, M]) :=
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => E_old w p.1 + u (S s w p)
      let f (σ : R_rep → ℝ^(N + 1)) := (((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫ - c) ^ 4
      let G_full (d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ
      let P_full := (gaussianReal 0 r).prod
        ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
      Integrable (fun w => ∫ σ, f (fun i => (σ i).1) ∂(Measure.pi fun _ : R_rep => G v w))
        auxLaw[N, M, r] ∧
        (∫ w, ∫ σ, f (fun i => (σ i).1) ∂(Measure.pi fun _ : R_rep => G v w) ∂auxLaw[N, M, r]) ≤
          K * ((∫ d, ∫ σ, f σ ∂(Measure.pi fun _ : R_rep => G_full d) ∂P_full) +
            ((N : ℝ) + 1)⁻¹ ^ 4) := by
  classical
  obtain ⟨B, -, hmom⟩ :=
    exists_shcherbinaTirozziAuxCavity_overlap_tails_and_moments κ₀ h₀ D Q R R_diff hκ₀
  obtain ⟨L, hL, htransfer⟩ :=
    exists_shcherbinaTirozziAuxCavity_le_add_exp (R_rep := R_rep) κ₀ h₀ D Q R R_diff hκ₀
  let B' : ℝ := max 1 B
  let A : ℝ := (4 * (B' + (C + Q) ^ 2)) ^ 2
  let K : ℝ := L * max 1 (4 ^ 4 * A)
  refine ⟨K, mul_pos hL (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro N M κ h t v q ρ rBar r u a b c hκ hh ht0 ht1 hv hq0 hqρ hρQ hrr hrR hdiff
    hM hconc hu0 hu1 hu2 hD hD₂ huD hc E_old S G f G_full P_full
  let m := if a = b then ρ else q
  let X (σ : R_rep → ℝ^(N + 1) × ℝ) := ((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫
  have hf : Measurable f :=
    ((((measurable_pi_apply a).inner (measurable_pi_apply b)).const_mul _).sub_const _).pow_const _
  have hX : Measurable X :=
    ((measurable_fst.comp (measurable_pi_apply a)).inner
      (measurable_fst.comp (measurable_pi_apply b))).const_mul _
  have hfb (σ : R_rep → ℝ^(N + 1)) :
      |f σ| ≤ (|((N : ℝ) + 1)⁻¹| + |c|) ^ 4 * ∏ i, (1 + ‖σ i‖) ^ 8 := by
    dsimp only [f]
    rw [abs_pow]
    have hpoly := abs_scaled_inner_sub_le_prod_one_add_norm
      (X := fun x : ℝ^(N + 1) => x) (fun _ => le_rfl) (((N : ℝ) + 1)⁻¹) c a b σ
    refine (pow_le_pow_left₀ (abs_nonneg _) hpoly 4).trans_eq ?_
    rw [mul_pow, ← Finset.prod_pow]
    simp_rw [← pow_mul]
  have hbound : |m - c| ≤ C + Q := by
    have hm : 0 ≤ m ∧ m ≤ Q := by
      dsimp only [m]
      split <;> constructor <;> linarith
    have hm_abs : |m| ≤ Q := (abs_of_nonneg hm.1).trans_le hm.2
    exact (abs_sub m c).trans ((add_le_add hm_abs hc).trans_eq (add_comm Q C))
  have hκpos : 0 < κ := hκ₀.trans_le hκ
  have hstate (s : ℝ) := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := R_rep) (N := N) (M := M) (h := h) (r := r) (v := s) (q := q) (ρ := ρ)
    hκpos hrr ht0 ht1 hu1.continuous.measurable hu0
    (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by linarith))
  have hmoment (s : ℝ) (k : ℕ) (hk : k ≠ 0)
      (hi : Integrable (fun w => ∫ σ, |X σ - m| ^ (2 * k)
        ∂(Measure.pi fun _ : R_rep => G s w)) auxLaw[N, M, r])
      (hle : ∫ w, ∫ σ, |X σ - m| ^ (2 * k)
        ∂(Measure.pi fun _ : R_rep => G s w) ∂auxLaw[N, M, r] ≤ B) :
      Integrable (fun w => ∫ σ, (X σ - c) ^ (2 * k)
        ∂(Measure.pi fun _ : R_rep => G s w)) auxLaw[N, M, r] ∧
        ∫ w, ∫ σ, (X σ - c) ^ (2 * k) ∂(Measure.pi fun _ : R_rep => G s w)
          ∂auxLaw[N, M, r] ≤ (4 * (B' + (C + Q) ^ 2)) ^ k := by
    have (w : AuxDis[N, M]) : IsProbabilityMeasure (G s w) := (hstate s).1 w
    have habs (x : ℝ) : |x| ^ (2 * k) = x ^ (2 * k) := by
      rw [← abs_pow, abs_of_nonneg ((even_two_mul k).pow_nonneg _)]
    have hi_inner (w : AuxDis[N, M]) :
        Integrable (fun σ => (X σ - m) ^ (2 * k)) (Measure.pi fun _ : R_rep => G s w) := by
      have hp : AEStronglyMeasurable (fun p : ℝ^(N + 1) × ℝ => p.1) (G s w) :=
        measurable_fst.aestronglyMeasurable
      have hmem := memLp_bilin_sub_pi_of_integrable_exp_sq_norm (G s w)
        (((N : ℝ) + 1)⁻¹ • innerSL ℝ) hp (show 0 < κ⁻¹ + 1 by positivity)
        ((hstate s).2.1 w) hp hp (fun _ => le_rfl) (fun _ => le_rfl) m a b (2 * k)
      exact (hmem.integrable_norm_pow (by omega)).congr (ae_of_all _ fun σ => by
        dsimp only
        rw [Real.norm_eq_abs, habs]
        rfl)
    simp_rw [habs] at hi hle
    have hB' : 1 ≤ B' := le_max_left _ _
    have hconst : (m - c) ^ (2 * k) ≤ ((C + Q) ^ 2) ^ k := by
      rw [← habs, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hbound 2) k
    have hshift := integral_integral_sub_pow_le_of_center (G := fun w => Measure.pi fun _ => G s w)
      hX hk (center := fun _ => m) c ((hstate s).2.2 _ ((hX.sub_const c).pow_const _)) hi_inner
      (show 0 ≤ B' by linarith) (sq_nonneg (C + Q)) hi
      (hle.trans ((le_max_right 1 B).trans (le_self_pow₀ hB' hk)))
      (integrable_const _) (by simpa only [integral_const, probReal_univ, one_smul] using hconst)
    exact hshift
  have h4 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    hmom N M κ h t s q ρ rBar r u D a b hκ hh ht0 ht1 hs.1 hs.2 hq0 hqρ hρQ hrr hrR
      hdiff hM hconc hu0 hu1 hu2 hD hD₂ huD
  have h8 : ∀ s ∈ Icc (0 : ℝ) 1,
      ∫ w, ∫ σ, f (fun i => (σ i).1) ^ 2 ∂(Measure.pi fun _ : R_rep => G s w)
        ∂auxLaw[N, M, r] ≤ A ^ 2 := fun s hs => by
    have h := (hmoment s 4 (by decide) (h4 s hs).2.2.2.2.1 (h4 s hs).2.2.2.2.2).2
    simpa only [f, X, A, ← pow_mul] using h
  have hvi : Integrable (fun w =>
      ∫ σ, f (fun i => (σ i).1) ∂(Measure.pi fun _ : R_rep => G v w)) auxLaw[N, M, r] :=
    (hmoment v 2 (by decide) (h4 v hv).2.2.1 (h4 v hv).2.2.2.1).1
  refine ⟨hvi, (htransfer N M κ h t q ρ rBar r u (A := A) hκ hh ht0 ht1 hq0 hqρ hρQ hrr hrR
    hdiff hM hconc hu0 hu1 hu2 hD hD₂ huD hf (fun _ => by dsimp only [f]; positivity)
    hfb (sq_nonneg _) hv h8).trans ?_⟩
  have herr : Real.exp (-((N : ℝ) + 1)) * A ≤
      (4 ^ 4 * A) * ((N : ℝ) + 1)⁻¹ ^ 4 := by
    calc
      _ ≤ ((4 : ℝ) / ((N : ℝ) + 1)) ^ 4 * A :=
        mul_le_mul_of_nonneg_right (Real.exp_neg_le_natCast_div_pow (by positivity) 4)
          (sq_nonneg _)
      _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring
  let J := ∫ d, ∫ σ, f σ ∂(Measure.pi fun _ : R_rep => G_full d) ∂P_full
  let C' : ℝ := max 1 (4 ^ 4 * A)
  let δ : ℝ := ((N : ℝ) + 1)⁻¹ ^ 4
  change L * (J + Real.exp (-((N : ℝ) + 1)) * A) ≤ (L * C') * (J + δ)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hL.le
  calc
    _ ≤ C' * J + C' * δ := by
      have hJ : 0 ≤ J :=
        integral_nonneg fun _ => integral_nonneg fun _ => by dsimp only [f]; positivity
      exact add_le_add (le_mul_of_one_le_left hJ (le_max_left _ _))
        (herr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    _ = _ := (mul_add _ _ _).symm

end SpinGlasses

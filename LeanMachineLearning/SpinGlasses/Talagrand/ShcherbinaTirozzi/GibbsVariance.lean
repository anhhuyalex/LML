/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.AffineTiltedVariance
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityEndpoint
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Moments
import Mathlib.Analysis.Convex.Mul

/-!
# A lower bound on the Shcherbina--Tirozzi spin variance

At fixed disorder the variance of each spin is bounded below by the reciprocal of the
coordinate curvature bound. Averaging and using site symmetry gives a lower bound on the
physical gap between the self-overlap and the two-replica overlap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- The directional variance bound for the coordinate of one spin with fixed disorder.
The bounds on the potential and its first two derivatives give the needed integrability.
The estimate requires neither concavity nor any assumption on the law of the disorder. -/
theorem inv_confinement_add_sum_sq_le_variance_shcherbinaTirozziGibbs
    {N M : ℕ} {κ h B D₁ D₂ : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u)) (hub : ∀ x, u x ≤ B)
    (h₁ : ∀ x, |deriv u x| ≤ D₁) (h₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) (i : Fin N) :
    (2 * κ + D₂ / (N : ℝ) * ∑ k, g k i ^ 2)⁻¹ ≤
      Var[(fun σ : ℝ^N => σ i);
        volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ] := by
  let a (k : Fin M) : (ℝ^N) →L[ℝ] ℝ :=
    innerSL ℝ (WithLp.toLp 2 (fun j => (Real.sqrt N)⁻¹ * g k j))
  let b : (ℝ^N) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (fun j => h * g₀ j))
  let v : ℝ^N := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hl : EuclideanSpace.proj i v = 1 := by simp [v]
  have ha (k : Fin M) : a k v = (Real.sqrt N)⁻¹ * g k i := by
    simp [a, v, EuclideanSpace.inner_single_right]
  have he (σ : ℝ^N) : κ * ‖σ‖ ^ 2 - ∑ k, u (a k σ + 0) - b σ =
      shcherbinaTirozziHamiltonian κ h u g g₀ σ := by
    have hfield (k : Fin M) : a k σ = (Real.sqrt N)⁻¹ * ∑ j, g k j * σ j :=
      inner_toLp_inv_sqrt_mul_eq _ _ _
    have hb : b σ = h * ∑ j, g₀ j * σ j := inner_toLp_inv_sqrt_mul_eq h g₀ σ
    simp only [add_zero, hfield, hb, shcherbinaTirozziHamiltonian]
  have hs : ∑ k, (a k v) ^ 2 = (N : ℝ)⁻¹ * ∑ k, g k i ^ 2 := by
    simp only [ha, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), Finset.mul_sum]
  have hb := sq_apply_le_variance_tilted_mul_of_affine_potential (μ₀ := volume)
    hκ hu hu' hub h₁ h₂ a (fun _ => 0) b (EuclideanSpace.proj i) v
  dsimp only at hb
  simp only [he, hl, hv, hs, one_pow, mul_one] at hb
  have hD₂ : 0 ≤ D₂ := (abs_nonneg _).trans (h₂ 0)
  have hpos : 0 < 2 * κ + D₂ / (N : ℝ) * ∑ k, g k i ^ 2 := by positivity
  rw [← one_div, div_le_iff₀ hpos]
  simp only [div_eq_mul_inv, mul_assoc]
  change 1 ≤ Var[(fun σ : ℝ^N => σ i); volume.tilted (- (fun σ : ℝ^N =>
    shcherbinaTirozziHamiltonian κ h u g g₀ σ))] *
    (2 * κ + D₂ * ((N : ℝ)⁻¹ * ∑ k, g k i ^ 2))
  exact hb

private theorem integrable_inv_and_inv_integral_le_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Integrable f P) (hle : ∀ᵐ w ∂P, c ≤ f w) :
    Integrable (fun w => (f w)⁻¹) P ∧ (∫ w, f w ∂P)⁻¹ ≤ ∫ w, (f w)⁻¹ ∂P := by
  have hinv : Integrable (fun w => (f w)⁻¹) P := by
    refine (integrable_const c⁻¹).mono' hf.aemeasurable.inv.aestronglyMeasurable ?_
    filter_upwards [hle] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hc.trans_le hw))]
    exact (inv_le_inv₀ (hc.trans_le hw) hc).2 hw
  have hconv : ConvexOn ℝ (Set.Ici c) (fun x : ℝ => x⁻¹) := by
    simpa only [zpow_neg, zpow_one] using (convexOn_zpow (𝕜 := ℝ) (-1)).subset
      (fun _ hx => hc.trans_le hx) (convex_Ici c)
  exact ⟨hinv, hconv.map_integral_le
    (continuousOn_id.inv₀ fun x hx => (hc.trans_le hx).ne') isClosed_Ici hle hf hinv⟩

/-- The difference of the physical overlaps is at least the reciprocal of the Gaussian
average of the fixed-disorder curvature bound. -/
theorem inv_confinement_add_load_le_shcherbinaTirozzi_overlap_sub
    {N M : ℕ} {κ h D₁ D₂ : ℝ} (hκ : 0 < κ) (hM : M ≤ 10 * (N + 1))
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hu0 : ∀ x, u x ≤ 0)
    (h₁ : ∀ x, |deriv u x| ≤ D₁) (h₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) :
    let P := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G (d : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ
    let ρ := ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂G d ∂P
    let q := ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂G d) ^ 2 ∂P
    (2 * κ + D₂ * (M / ((N : ℝ) + 1)))⁻¹ ≤ ρ - q := by
  intro P G ρ q
  let i := Fin.last N
  let X (σ : ℝ^(N + 1)) := σ i
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hprob (d) : IsProbabilityMeasure (G d) :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu.continuous.measurable hu0 d.1 d.2
  have hcoord : Measurable X :=
    (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).measurable
  have hSpin (d : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :
      MemLp (fun σ : ℝ^(N + 1) => σ) 2 (G d) :=
    memLp_id_shcherbinaTirozziGibbs hκ hu.continuous.measurable hu0 d.1 d.2
  have hX2 (d) : MemLp X 2 (G d) :=
    (hSpin d).mono hcoord.aestronglyMeasurable (ae_of_all _ fun σ => PiLp.norm_apply_le σ i)
  have hmeas (f : ℝ^(N + 1) → ℝ) (hf : Measurable f) :
      Measurable (fun d => ∫ σ, f σ ∂G d) :=
    measurable_integral_tilted (measurable_shcherbinaTirozziHamiltonian κ h
      hu.continuous.measurable).neg hf
  let D := max |u 0| D₁
  have hGrow (x : ℝ) : -D * (1 + |x|) ≤ u x := by
    have hd := abs_sub_le_mul_abs_sub_of_abs_deriv_le hu h₁ x 0
    rw [sub_zero] at hd
    have h₀ : -D ≤ u 0 :=
      (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
    have hD : D₁ * |x| ≤ D * |x| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    linarith [neg_le_of_abs_le hd]
  obtain ⟨K, -, hK⟩ :=
    exists_integral_integral_sq_norm_pow_shcherbinaTirozziGibbs_le κ |h| D hκ
  have hnorm : Integrable (fun d => ∫ σ, ‖σ‖ ^ 2 ∂G d) P := by
    simpa only [mul_one] using
      (hK (N + 1) M 1 κ h u le_rfl le_rfl hM (by omega) hu.continuous.measurable hu0 hGrow).1
  obtain ⟨hρ, hq⟩ :=
    integral_shcherbinaTirozzi_overlaps_eq_last_spin (h := h) hκ hu.continuous.measurable hu0
      G (fun _ => rfl) P rfl hnorm
  have hsqle (d) : (∫ σ, X σ ^ 2 ∂G d) ≤ ∫ σ, ‖σ‖ ^ 2 ∂G d := by
    refine integral_mono (hX2 d).integrable_sq (hSpin d).norm.integrable_sq fun σ => ?_
    rw [← sq_abs (X σ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le σ i) 2
  have hsq : Integrable (fun d => ∫ σ, X σ ^ 2 ∂G d) P :=
    hnorm.mono' (hmeas _ (hcoord.pow_const _)).aestronglyMeasurable
      (ae_of_all _ fun d => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        exact hsqle d)
  have he (d) : (∫ σ, X σ ^ 2 ∂G d) - (∫ σ, X σ ∂G d) ^ 2 = Var[X; G d] := by
    have := hprob d
    exact (variance_eq_sub (hX2 d)).symm
  have hmean : Integrable (fun d => (∫ σ, X σ ∂G d) ^ 2) P :=
    hsq.mono' ((hmeas _ hcoord).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun d => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sub_nonneg.1 ((he d).symm ▸ variance_nonneg X (G d)))
  have hgap : ρ - q = ∫ d, Var[X; G d] ∂P := by
    change (∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂G d ∂P) -
      (∫ d, ((N : ℝ) + 1)⁻¹ * ∑ j, (∫ σ, σ j ∂G d) ^ 2 ∂P) = _
    rw [hρ, hq, ← integral_sub hsq hmean]
    exact integral_congr_ae (ae_of_all _ he)
  let f (d : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
    2 * κ + D₂ / ((N : ℝ) + 1) * ∑ k, d.1 k i ^ 2
  have hD₂ : 0 ≤ D₂ := (abs_nonneg _).trans (h₂ 0)
  have hfm (k : Fin M) : MeasurePreserving
      (fun d : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) => d.1 k i)
      P (gaussianReal 0 1) := by
    dsimp only [P]
    exact (measurePreserving_eval (fun _ : Fin (N + 1) => gaussianReal 0 1) i).comp
      ((measurePreserving_eval
        (fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) k).comp
          measurePreserving_fst)
  have hint (k : Fin M) : Integrable (fun d => d.1 k i ^ 2) P := by
    have hgi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    rw [← (hfm k).map_eq] at hgi
    exact hgi.comp_measurable (hfm k).measurable
  have hfs := integrable_finsetSum Finset.univ fun k _ => hint k
  have hf : Integrable f P := (integrable_const _).add (hfs.const_mul _)
  have hfmin (d) : 2 * κ ≤ f d := le_add_of_nonneg_right (by positivity)
  obtain ⟨hfi, hJ⟩ := integrable_inv_and_inv_integral_le_of_ae_le
    (show 0 < 2 * κ by positivity) hf (ae_of_all _ hfmin)
  have hIntegral : (∫ d, f d ∂P) = 2 * κ + D₂ * (M / ((N : ℝ) + 1)) := by
    have hg : (∫ z, z ^ 2 ∂gaussianReal 0 1) = 1 := by
      simpa [variance_eq_integral measurable_id.aemeasurable, integral_id_gaussianReal] using
        (variance_id_gaussianReal (μ := 0) (v := 1))
    have hj (k : Fin M) : (∫ d, d.1 k i ^ 2 ∂P) = 1 := by
      have he := integral_map (μ := P) (f := fun z : ℝ => z ^ 2)
        (hfm k).measurable.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
      rw [(hfm k).map_eq] at he
      exact he.symm.trans hg
    simp only [f, integral_add (integrable_const _) (hfs.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_finsetSum _ (fun k _ => hint k),
      hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  rw [hgap, ← hIntegral]
  refine hJ.trans ?_
  refine integral_mono hfi ((hsq.sub hmean).congr (ae_of_all _ he)) fun d => ?_
  simpa only [f, X, G, Nat.cast_add, Nat.cast_one] using
    inv_confinement_add_sum_sq_le_variance_shcherbinaTirozziGibbs
      hκ hu hu' hu0 h₁ h₂ d.1 d.2 i

end SpinGlasses

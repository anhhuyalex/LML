/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiEvalPair
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
import LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianRowDecoupling

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OneRowEstimates
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConstraintPotential
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionConfined
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ExponentialNormMoment
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RowSplitting

/-!
# The change of the overlaps when one constraint is added

The mean overlaps `𝔼⟨R₁₁⟩` and `𝔼⟨R₁₂⟩` of the Shcherbina--Tirozzi model change by at most `K / N`
when one constraint is added. The first order term of the change is the mean of a centered overlap,
which is zero; what remains is a product of two centered overlaps, which has size `1 / N`.

## Main declarations

* `SpinGlasses.exists_abs_overlap_increment_le`
-/

public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- The square of a centered overlap of two replicas, which may coincide. -/
private theorem integrable_sq_pair_overlap_sub_and_integral_le {N : ℕ} {J : Type*} [Fintype J]
    [DecidableEq J] {G : Measure (ℝ^N)} [IsProbabilityMeasure G] {ρ q : ℝ}
    (h₁ : MemLp (fun x : ℝ^N => (N : ℝ)⁻¹ * ‖x‖ ^ 2 - ρ) 2 G)
    (h₂ : MemLp (fun p : ℝ^N × ℝ^N => (N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) 2 (G.prod G)) (a b : J) :
    Integrable (fun σ : J → ℝ^N => ((N : ℝ)⁻¹ * ⟪σ a, σ b⟫ - if a = b then ρ else q) ^ 2)
        (Measure.pi fun _ : J => G) ∧
      ∫ σ : J → ℝ^N, ((N : ℝ)⁻¹ * ⟪σ a, σ b⟫ - if a = b then ρ else q) ^ 2
          ∂(Measure.pi fun _ : J => G) ≤
        (∫ x : ℝ^N, ((N : ℝ)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂G) +
          ∫ p : ℝ^N × ℝ^N, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) ^ 2 ∂(G.prod G) := by
  have h := integrable_and_integral_pi_pair h₁.integrable_sq h₂.integrable_sq a b
  have e (σ : J → ℝ^N) : (if a = b then ((N : ℝ)⁻¹ * ‖σ a‖ ^ 2 - ρ) ^ 2 else
      ((N : ℝ)⁻¹ * ⟪σ a, σ b⟫ - q) ^ 2) =
        ((N : ℝ)⁻¹ * ⟪σ a, σ b⟫ - if a = b then ρ else q) ^ 2 := by
    split
    · next hab => rw [hab, real_inner_self_eq_norm_sq]
    · rfl
  simp only [e] at h
  refine ⟨h.1, h.2.trans_le ?_⟩
  split
  · exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  · exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

/-- Polynomial growth of a centered overlap of two replicas. -/
private theorem exists_abs_overlap_sub_le_prod {N : ℕ} (b₀ : Fin 2) (a : ℝ) :
    ∃ C : ℝ, ∀ σ : Fin 2 → ℝ^N, |(N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - a| ≤ C * ∏ r, (1 + ‖σ r‖) ^ 2 := by
  refine ⟨(N : ℝ)⁻¹ + |a|, fun σ => ?_⟩
  have h0 := norm_nonneg (σ 0)
  have h1 := norm_nonneg (σ 1)
  have hP : 1 ≤ (1 + ‖σ 0‖) ^ 2 * (1 + ‖σ 1‖) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [h0]))
      (one_le_pow₀ (by linarith only [h1]))
  have hin : |⟪σ 0, σ b₀⟫| ≤ (1 + ‖σ 0‖) ^ 2 * (1 + ‖σ 1‖) ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have e0 : 1 ≤ (1 + ‖σ 1‖) ^ 2 := one_le_pow₀ (by linarith only [h1])
    fin_cases b₀
    · calc ‖σ 0‖ * ‖σ 0‖ ≤ (1 + ‖σ 0‖) ^ 2 * 1 := by nlinarith only [h0]
        _ ≤ _ := mul_le_mul_of_nonneg_left e0 (by positivity)
    · calc ‖σ 0‖ * ‖σ 1‖ ≤ (1 + ‖σ 0‖) ^ 2 * (1 + ‖σ 1‖) ^ 2 :=
          mul_le_mul (by nlinarith only [h0]) (by nlinarith only [h1]) h1 (by positivity)
        _ = _ := rfl
  rw [Fin.prod_univ_two]
  calc _ ≤ |(N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫| + |a| := abs_sub _ _
    _ ≤ (N : ℝ)⁻¹ * ((1 + ‖σ 0‖) ^ 2 * (1 + ‖σ 1‖) ^ 2) +
        |a| * ((1 + ‖σ 0‖) ^ 2 * (1 + ‖σ 1‖) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
      exact add_le_add (mul_le_mul_of_nonneg_left hin (by positivity))
        (le_mul_of_one_le_right (abs_nonneg a) hP)
    _ = _ := by ring

/-- The product of two functions whose squares have a mean at most `c`. -/
private theorem integrable_abs_mul_abs_and_integral_le {A : Type*} [MeasurableSpace A]
    {P : Measure A} {f g : A → ℝ} {c : ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable (fun x => f x ^ 2) P ∧ ∫ x, f x ^ 2 ∂P ≤ c)
    (hg : Integrable (fun x => g x ^ 2) P ∧ ∫ x, g x ^ 2 ∂P ≤ c) :
    Integrable (fun x => |f x| * |g x|) P ∧ ∫ x, |f x| * |g x| ∂P ≤ c := by
  have hle (x : A) : |f x| * |g x| ≤ (f x ^ 2 + g x ^ 2) / 2 := by
    rw [← sq_abs (f x), ← sq_abs (g x)]
    linarith only [two_mul_le_add_sq |f x| |g x|]
  have hi : Integrable (fun x => |f x| * |g x|) P :=
    ((hf.1.add hg.1).div_const 2).mono' (hfm.norm.mul hgm.norm).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact hle x)
  refine ⟨hi, (integral_mono hi ((hf.1.add hg.1).div_const 2) hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_div, integral_add hf.1 hg.1]
  linarith only [hf.2, hg.2]

/-- A function of two replicas which is a centered overlap changes to second order when a row is
added, at each fixed disorder. -/
private theorem abs_integral_centered_overlap_row_sub_le {N : ℕ} {κ B c D ρ q : ℝ} (hκ : 0 < κ)
    (hB : 0 ≤ B) {E₀ : ℝ^N → ℝ} (hE₀ : Measurable E₀) (hconf : ∀ x, E₀ x ≤ B * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ x, ‖x‖ ≤ 1 → -c ≤ E₀ x) (hq : 0 ≤ q) (hqρ : q ≤ ρ) {v : ℝ → ℝ}
    (hv : IsConstraintPotential D v)
    (hJ : Integrable (fun x : ℝ^N => Real.exp ((4 * D) ^ 2 / 2 * ((N : ℝ)⁻¹ * ‖x‖ ^ 2)))
      (Measure.tilted volume E₀))
    (h₁ : MemLp (fun x : ℝ^N => (N : ℝ)⁻¹ * ‖x‖ ^ 2 - ρ) 2 (Measure.tilted volume E₀))
    (h₂ : MemLp (fun p : ℝ^N × ℝ^N => (N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) 2
      ((Measure.tilted volume E₀).prod (Measure.tilted volume E₀))) (b₀ : Fin 2) :
    |(∫ g, ∫ σ : Fin 2 → ℝ^N, ((N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then ρ else q)
        ∂(Measure.pi fun _ : Fin 2 => Measure.tilted volume fun x =>
          E₀ x + v ((Real.sqrt N)⁻¹ * ∑ i, g i * x i))
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)) -
      ∫ σ : Fin 2 → ℝ^N, ((N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then ρ else q)
        ∂(Measure.pi fun _ : Fin 2 => Measure.tilted volume E₀)| ≤
      9 * (2 + 2 * D) ^ 4 * (32 * Real.exp (4 * D)) * Real.exp ((4 * D) ^ 2 / 2 * ρ) *
        (((∫ x : ℝ^N, ((N : ℝ)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂(Measure.tilted volume E₀)) +
          ∫ p : ℝ^N × ℝ^N, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) ^ 2
            ∂((Measure.tilted volume E₀).prod (Measure.tilted volume E₀))) *
          ∫ x : ℝ^N, Real.exp ((4 * D) ^ 2 / 2 * ((N : ℝ)⁻¹ * ‖x‖ ^ 2))
            ∂(Measure.tilted volume E₀)) := by
  set G := Measure.tilted volume E₀
  have hG : IsProbabilityMeasure G := isProbabilityMeasure_tilted_of_confining volume hκ hE₀
    (A := 0) (B := B) fun x => by simpa only [zero_add] using hconf x
  have hD := hv.bound_nonneg
  let U (a b : Option (Option (Fin 2))) (σ : Option (Option (Fin 2)) → ℝ^N) : ℝ :=
    (N : ℝ)⁻¹ * ⟪σ a, σ b⟫ - if a = b then ρ else q
  set XY := (∫ x : ℝ^N, ((N : ℝ)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂G) +
    ∫ p : ℝ^N × ℝ^N, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) ^ 2 ∂(G.prod G) with hXY
  have hU (a b : Option (Option (Fin 2))) :
      Integrable (fun σ => U a b σ ^ 2) (Measure.pi fun _ : Option (Option (Fin 2)) => G) ∧
        ∫ σ, U a b σ ^ 2 ∂(Measure.pi fun _ : Option (Option (Fin 2)) => G) ≤ XY :=
    integrable_sq_pair_overlap_sub_and_integral_le h₁ h₂ a b
  have hUm (a b : Option (Option (Fin 2))) : Measurable (U a b) := by fun_prop
  have hint (a b : Option (Option (Fin 2))) := integrable_abs_mul_abs_and_integral_le
    (hUm (some (some 0)) (some (some b₀))) (hUm a b) (hU _ _) (hU a b)
  have hs : (Real.sqrt N)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt N.cast_nonneg]
  have hx (x : ℝ^N) : Real.exp (((Fintype.card (Fin 2) + 2 : ℕ) * D) ^ 2 *
      ((N : ℝ)⁻¹ * ‖x‖ ^ 2 + ρ) / 2) = Real.exp ((4 * D) ^ 2 / 2 * ρ) *
        Real.exp ((4 * D) ^ 2 / 2 * ((N : ℝ)⁻¹ * ‖x‖ ^ 2)) :=
    Real.exp_sq_mul_add_div_two (4 * D) _ ρ
  have hif : (if (some (some (0 : Fin 2)) : Option (Option (Fin 2))) = some (some b₀) then ρ
      else q) = if 0 = b₀ then ρ else q := by simp only [Option.some.injEq]
  obtain ⟨C, hC⟩ := exists_abs_overlap_sub_le_prod (N := N) b₀ (if 0 = b₀ then ρ else q)
  have h := abs_integral_pi_tilted_row_sub_self_le (R := Fin 2) hκ hB hE₀ hconf hlow
    (s := (Real.sqrt N)⁻¹) hq hqρ hv.differentiable hv.differentiable_deriv hv.nonpos hv.growth
    hv.abs_deriv_le hv.abs_deriv_deriv_le
    (F := fun σ => (N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then ρ else q) (by fun_prop) hC
    (by simp only [hs, hx]; exact hJ.const_mul _)
    (fun a b => by simpa only [U, hif, hs] using (hint a b).1)
  simp only [hs, hx, integral_const_mul] at h
  refine h.trans ?_
  have hJ0 : 0 ≤ ∫ x : ℝ^N, Real.exp ((4 * D) ^ 2 / 2 * ((N : ℝ)⁻¹ * ‖x‖ ^ 2)) ∂G :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c := XY)
      (by simpa only [U, hif] using (hint a b).2) (by positivity))
        (mul_nonneg (Real.exp_pos _).le hJ0)) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul, abs_of_nonneg hD]
  push_cast
  ring

/-- The change of a centered overlap to second order when a row is added to the model, at fixed
disorder. -/
private theorem abs_integral_centered_overlap_add_row_sub_le {N M : ℕ} {κ h D ρ q Q w : ℝ}
    (hκ : 0 < κ) {u : Fin M → ℝ → ℝ} (hu : ∀ j, IsConstraintPotential D (u j)) {v : ℝ → ℝ}
    (hv : IsConstraintPotential D v) (hq : 0 ≤ q) (hqρ : q ≤ ρ) (hρQ : ρ ≤ Q) (d : Dis[N, M])
    (he : Integrable (fun x : ℝ^N => Real.exp ((4 * D) ^ 2 / 2 * ((N : ℝ)⁻¹ * ‖x‖ ^ 2)))
      gibbs[κ, h, u, d])
    (hw : ((∫ σ : ℝ^N, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) ^ 2 ∂gibbs[κ, h, u, d]) +
      ∫ p : ℝ^N × ℝ^N, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) ^ 2
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d])) *
      ∫ σ : ℝ^N, Real.exp ((4 * D) ^ 2 / 2 * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂gibbs[κ, h, u, d] ≤ w)
    (b₀ : Fin 2) :
    |(∫ g, ∫ σ : Fin 2 → ℝ^N, ((N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then ρ else q)
        ∂(Measure.pi fun _ : Fin 2 => Measure.tilted volume fun x =>
          -shcherbinaTirozziHamiltonian κ h u d.1 d.2 x + v ((Real.sqrt N)⁻¹ * ∑ i, g i * x i))
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)) -
      ∫ σ : Fin 2 → ℝ^N, ((N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then ρ else q)
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d])| ≤
      9 * (2 + 2 * D) ^ 4 * (32 * Real.exp (4 * D)) * Real.exp ((4 * D) ^ 2 / 2 * Q) * w := by
  have hD := hv.bound_nonneg
  have hum (j : Fin M) := (hu j).measurable
  have hu0 (j : Fin M) := (hu j).nonpos
  obtain ⟨B, c, hB, hconf, hlow⟩ := exists_confinement_shcherbinaTirozziHamiltonian κ h
    (fun j => (hu j).differentiable.continuous) hu0 d
  obtain ⟨m1, m2⟩ := memLp_shcherbinaTirozzi_overlaps_sub (h := h) hκ hum hu0 d ρ q 2
  refine (abs_integral_centered_overlap_row_sub_le hκ hB
    (measurable_shcherbinaTirozziHamiltonian_apply κ h hum d.1 d.2).neg
    hconf hlow hq hqρ hv he m1 m2 b₀).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hρQ (by positivity))) (by positivity)) hw
        (mul_nonneg (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (integral_nonneg fun _ => sq_nonneg _)) (integral_nonneg fun _ => (Real.exp_pos _).le))
        (by positivity))

/-- The averages of the centered overlaps, written with two replicas. -/
private theorem integrable_and_integral_centered_overlap {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (a b : ℝ)
    {V : Dis[N, M] → ℝ} (hV : Integrable V law[N, M])
    (hVd : ∀ d : Dis[N, M], (∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - a| ∂gibbs[κ, h, u, d]) +
      ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - b|
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ≤ V d) (b₀ : Fin 2) :
    Integrable (fun d : Dis[N, M] => ∫ σ : Fin 2 → ℝ^N,
        ((N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then a else b)
          ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d])) law[N, M] ∧
      ∫ d : Dis[N, M], ∫ σ : Fin 2 → ℝ^N, ((N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then a else b)
          ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) ∂law[N, M] =
        if 0 = b₀ then selfOverlap[N, M, κ, h, u] - a else overlap[N, M, κ, h, u] - b := by
  have hprob (d : Dis[N, M]) : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu hu0 d.1 d.2
  have hL (d : Dis[N, M]) (a b : ℝ) := memLp_shcherbinaTirozzi_overlaps_sub (h := h) hκ hu hu0 d a b
    2
  have hval (d : Dis[N, M]) : ∫ σ : Fin 2 → ℝ^N,
      ((N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then a else b)
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) =
      (if 0 = b₀ then ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] else
        ∫ p : ℝ^N × ℝ^N, (N : ℝ)⁻¹ * ⟪p.1, p.2⟫ ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d])) -
          if 0 = b₀ then a else b := by
    have i1 : Integrable (fun σ : ℝ^N => (N : ℝ)⁻¹ * ‖σ‖ ^ 2) gibbs[κ, h, u, d] := by
      simpa only [sub_zero] using (hL d 0 0).1.integrable one_le_two
    have i2 : Integrable (fun p : ℝ^N × ℝ^N => (N : ℝ)⁻¹ * ⟪p.1, p.2⟫)
        (gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) := by
      simpa only [sub_zero] using (hL d 0 0).2.integrable one_le_two
    have h1 := integrable_and_integral_pi_pair i1 i2 (0 : Fin 2) b₀
    have e (σ : Fin 2 → ℝ^N) : (if 0 = b₀ then (N : ℝ)⁻¹ * ‖σ 0‖ ^ 2 else
        (N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫) = (N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ := by
      split
      · next hb => rw [← hb, real_inner_self_eq_norm_sq]
      · rfl
    simp only [e] at h1
    rw [integral_sub_const_of_isProbabilityMeasure _ _ _ h1.1, h1.2]
  have hm : Measurable fun d : Dis[N, M] => ∫ σ : Fin 2 → ℝ^N,
      ((N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then a else b)
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) :=
    measurable_integral_pi_tilted
      (E := fun (d : Dis[N, M]) σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)
      (measurable_shcherbinaTirozziHamiltonian (N := N) κ h hu).neg
      (G := fun _ (σ : Fin 2 → ℝ^N) => (N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then a else b)
      (by fun_prop)
  have hi : Integrable (fun d : Dis[N, M] => ∫ σ : Fin 2 → ℝ^N,
      ((N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then a else b)
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d])) law[N, M] := by
    refine hV.mono' hm.aestronglyMeasurable (ae_of_all _ fun d => le_trans ?_ (hVd d))
    have h1 := integrable_and_integral_pi_pair ((hL d a b).1.integrable one_le_two).abs
      ((hL d a b).2.integrable one_le_two).abs (0 : Fin 2) b₀
    refine (norm_integral_le_of_norm_le h1.1 (ae_of_all _ fun σ => ?_)).trans (h1.2.trans_le ?_)
    · split
      · next hb => rw [← hb, real_inner_self_eq_norm_sq, Real.norm_eq_abs]
      · exact (Real.norm_eq_abs _).le
    · split
      · exact le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)
      · exact le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _)
  refine ⟨hi, ?_⟩
  simp only [hval] at hi ⊢
  have hi' := hi.add (integrable_const (if 0 = b₀ then a else b))
  simp only [Pi.add_def, sub_add_cancel] at hi'
  rw [integral_sub hi' (integrable_const _), integral_const, probReal_univ, one_smul]
  split <;> rfl

/-- **Adding one constraint: the overlaps to second order.** For `N ≥ N₀`, the mean overlaps with
and without the constraint `k` differ by at most `K / N`. -/
theorem exists_abs_overlap_increment_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin (M + 1) → ℝ → ℝ) (k : Fin (M + 1)),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M + 1 ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      |selfOverlap[N, M + 1, κ, h, u] - selfOverlap[N, M, κ, h, fun j => u (k.succAbove j)]| ≤
          K / N ∧
        |overlap[N, M + 1, κ, h, u] - overlap[N, M, κ, h, fun j => u (k.succAbove j)]| ≤
          K / N := by
  obtain ⟨_, Q, N₁, _, hQ, hN₁, hW⟩ := IsConstraintPotential.exists_weighted_overlap_error_le
    κ₀ h₀ D hκ₀ (t := (4 * D) ^ 2 / 2) (by positivity)
  obtain ⟨K, N₂, hK, hN₂, hS⟩ := IsConstraintPotential.exists_weighted_overlap_error_sq_le
    κ₀ h₀ D hκ₀ (t := (4 * D) ^ 2 / 2) (by positivity)
  obtain ⟨_, N₃, _, hN₃, hV⟩ := exists_integral_abs_overlap_sub_removeRow_le κ₀ h₀ D hκ₀
  let A : ℝ := 9 * (2 + 2 * D) ^ 4 * (32 * Real.exp (4 * D)) * Real.exp ((4 * D) ^ 2 / 2 * Q)
  refine ⟨|A| * K, max N₁ (max N₂ N₃), by positivity, hN₁.trans_le (le_max_left _ _),
    fun N M κ h u k hN hκ hh hM hu => ?_⟩
  obtain ⟨hNa, hNb, hNc⟩ : N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N := by simpa only [max_le_iff] using hN
  have hD := (hu 0).bound_nonneg
  have hκ0 := hκ₀.trans_le hκ
  have hum (j : Fin (M + 1)) := (hu j).measurable
  have hu0 (j : Fin (M + 1)) := (hu j).nonpos
  set ρ := selfOverlap[N, M, κ, h, fun j => u (k.succAbove j)] with hρ
  set q := overlap[N, M, κ, h, fun j => u (k.succAbove j)] with hq
  obtain ⟨hq0, hqρ, hρQ, he, hW'⟩ := hW N M κ h (fun j => u (k.succAbove j)) hNa hκ hh (by omega)
    (fun j => hu _) ρ q hρ hq
  obtain ⟨W, hWi, hWle, hWd⟩ := hS N M κ h (fun j => u (k.succAbove j)) hNb hκ hh (by omega)
    (fun j => hu _) ρ q hρ hq
  obtain ⟨V, hVi, -, hVd⟩ := hV N M κ h u k hNc hκ hh hM hu ρ q hρ hq
  obtain ⟨W₁, hW₁i, -, hW₁d⟩ := hW' ρ q
  have key (b₀ : Fin 2) :
      |if 0 = b₀ then selfOverlap[N, M + 1, κ, h, u] - ρ else overlap[N, M + 1, κ, h, u] - q| ≤
        |A| * K / N := by
    obtain ⟨hf, hf'⟩ := integrable_and_integral_centered_overlap (h := h) hκ0 hum hu0 ρ q hVi hVd b₀
    obtain ⟨hz, hz'⟩ := integrable_and_integral_centered_overlap (N := N) (h := h) hκ0
      (u := fun j => u (k.succAbove j)) (fun j => hum _) (fun j => hu0 _) ρ q hW₁i (fun d => by
        refine le_trans (le_mul_of_one_le_right (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
          (integral_nonneg fun _ => abs_nonneg _)) ?_) (hW₁d d)
        have : IsProbabilityMeasure gibbs[κ, h, fun j => u (k.succAbove j), d] :=
          isProbabilityMeasure_shcherbinaTirozziGibbs hκ0 (fun j => hum _) (fun j => hu0 _) d.1 d.2
        exact one_le_integral_exp_mul (by positivity) (ae_of_all _ fun σ => by positivity)
          (he d)) b₀
    have hz0 : (if 0 = b₀ then ρ - ρ else q - q) = 0 := by split <;> exact sub_self _
    rw [← hρ, ← hq, hz0] at hz'
    obtain ⟨hs, hs'⟩ := integral_integral_pi_shcherbinaTirozziGibbs_eq_removeRow hum k
      (F := fun _ (σ : Fin 2 → ℝ^N) => (N : ℝ)⁻¹ * ⟪σ 0, σ b₀⟫ - if 0 = b₀ then ρ else q)
      (by fun_prop) hf
    have e := integral_sub hs hz
    rw [hz', sub_zero, ← hs'] at e
    rw [← hf', ← e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hWi.const_mul |A|) (ae_of_all _ fun d => ?_)).trans ?_
    · exact (abs_integral_centered_overlap_add_row_sub_le hκ0 (fun j => hu _) (hu k) hq0 hqρ hρQ d
        (he d) (hWd d) b₀).trans (mul_le_mul_of_nonneg_right (le_abs_self A) ((mul_nonneg
          (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
            (integral_nonneg fun _ => (Real.exp_pos _).le)).trans (hWd d)))
    · rw [integral_const_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hWle (abs_nonneg A)
  exact ⟨by simpa using key 0, by simpa using key 1⟩

end SpinGlasses

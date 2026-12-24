/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityTails

/-!
# The Shcherbina--Tirozzi model: the auxiliary cavity path with the full disorder

`AuxiliaryCavityDerivative.lean` differentiates `v ↦ ν_{t,v}(f ∏_l ψ_l(S_v^l))` with the disorder
`(d, w)`, in which the row of the isolated constraint is a separate variable. The estimates along
the path use the disorder `((y, (g, g₀)), z)`, where this row is the last row of `g`. This file
states continuity in `v` and Lemma 3.2.8 of Talagrand, *Spin Glasses: A Challenge for
Mathematicians*, Vol. I, for the second form. The derivative is bounded by any common bound for the
averages `ν_{t,v}(|f| |R^t_{a,b} - (ρ if a = b else q)|)`, where `R^t` is the overlap whose last
term carries the factor `t`.

## Main declarations

* `SpinGlasses.integrable_and_integral_shcherbinaTirozziAuxCavity_eq_shared`: the averages of
  `f ∏_l ψ_l(S_v^l)` in the two forms are equal.
* `SpinGlasses.continuousOn_integral_shcherbinaTirozziAuxCavity`: continuity in `v` on `[0, 1]`.
* `SpinGlasses.exists_hasDerivAt_integral_shcherbinaTirozziAuxCavity_abs_le`: Lemma 3.2.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal Topology RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The overlap whose last term carries the factor `t ∈ [0, 1]` is the inner product of the images
of the spins under a map that does not increase the norm. -/
theorem exists_contraction_inner_eq_truncated (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ T : ℝ^(N + 1) → ℝ^(N + 1), Measurable T ∧ (∀ x, ‖T x‖ ≤ ‖x‖) ∧
      ∀ x y, ⟪T x, T y⟫ =
        (∑ i : Fin N, x i.castSucc * y i.castSucc) + t * (x (Fin.last N) * y (Fin.last N)) := by
  let T (x : ℝ^(N + 1)) : ℝ^(N + 1) :=
    WithLp.toLp 2 fun i => (if i = Fin.last N then Real.sqrt t else 1) * x i
  have hT : Continuous T := by
    dsimp only [T]
    fun_prop
  refine ⟨T, hT.measurable, fun x => ?_, fun x y => ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [T]
    rw [mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    split
    · rwa [Real.sq_sqrt ht0]
    · rw [one_pow]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_castSucc (n := N)]
    simp only [T, (Fin.castSucc_lt_last _).ne, reduceIte, one_mul]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => mul_comm _ _) ?_
    linear_combination (x (Fin.last N) * y (Fin.last N)) * Real.mul_self_sqrt ht0

/-- The product of a spin observable, read on all but two replicas, and a centered overlap whose
last term carries the factor `t` is measurable and has polynomial growth. -/
theorem measurable_and_abs_mul_truncated_overlap_le {R : Type*} [Fintype R] {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) (a b : Option (Option R)) (c : ℝ) :
    (Measurable fun σ : Option (Option R) → ℝ^(N + 1) =>
      |f fun l => σ (some (some l))| * |cavOverlap[N, t, σ a, σ b] - c|) ∧
    ∀ σ : Option (Option R) → ℝ^(N + 1),
      |(|f fun l => σ (some (some l))| * |cavOverlap[N, t, σ a, σ b] - c|)| ≤
        |C| * (|((N : ℝ) + 1)⁻¹| + |c|) * ∏ l, (1 + ‖σ l‖) ^ (m + 2) := by
  refine ⟨(continuous_abs.measurable.comp (hf.comp (measurable_pi_iff.2 fun l =>
    measurable_pi_apply (some (some l))))).mul (continuous_abs.measurable.comp (by fun_prop)),
    fun σ => ?_⟩
  obtain ⟨T, -, hT, hTi⟩ := exists_contraction_inner_eq_truncated N ht0 ht1
  have h₁ := abs_comp_le_prod_of_injective hfb (g := id) (fun _ => le_rfl)
    ((Option.some_injective _).comp (Option.some_injective R)) σ
  have h₂ := abs_scaled_inner_sub_le_prod_one_add_norm hT ((N : ℝ) + 1)⁻¹ c a b σ
  rw [hTi] at h₂
  simp only [abs_mul, abs_abs]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans_eq ?_
  simp only [pow_add, Finset.prod_mul_distrib]
  ring

universe u

variable {R : Type u} [Fintype R]

/-- **The two forms of `ν_{t,v}(f ∏_l ψ_l(S_v^l))`:** for a spin observable `f` of polynomial growth
and bounded measurable factors `ψ_l`, the average is the same when the row of the isolated
constraint is a separate variable and when it is the last row of the constraint matrix. In the
second form it is integrable over the disorder. -/
theorem integrable_and_integral_shcherbinaTirozziAuxCavity_eq_shared {κ h : ℝ} (hκ : 0 < κ)
    (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (q ρ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁) {ψ : R → ℝ → ℝ} (hψ : ∀ l, Measurable (ψ l)) {M₀ : ℝ}
    (hM₀ : ∀ l x, |ψ l x| ≤ M₀) {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) :
    Integrable (fun w => ∫ σ : R → ℝ^(N + 1) × ℝ,
        f (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t v q ρ w (σ l))
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
        auxLaw[N, M, r] ∧
      (∫ d, ∫ w : Fin (N + 1) ⊕ Unit → ℝ, ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun l => (σ l).1) *
          ∏ l, ψ l (Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
            ((∑ i : Fin N, w (Sum.inl i.castSucc) * (σ l).1 i.castSucc) +
              Real.sqrt t * (w (Sum.inl (Fin.last N)) * (σ l).1 (Fin.last N)))) +
          Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * (σ l).2))
        ∂(Measure.pi fun _ : R => ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 p.1
            + u (Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
            ((∑ i : Fin N, w (Sum.inl i.castSucc) * p.1 i.castSucc) +
              Real.sqrt t * (w (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
          Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)))
        ∂(Measure.pi fun _ => gaussianReal 0 1) ∂cavLaw[N, M, r]) =
      ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
        f (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t v q ρ w (σ l))
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r] := by
  let S₀ (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) : ℝ :=
    Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, w (Sum.inl i.castSucc) * p.1 i.castSucc) +
          Real.sqrt t * (w (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
      Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
  have hm : Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) × (R → ℝ^(N + 1) × ℝ) =>
      f (fun l => (p.2 l).1) * ∏ l, ψ l (S₀ p.1 (p.2 l)) :=
    (hf.comp (by fun_prop)).mul (Finset.measurable_prod _ fun l _ => (hψ l).comp (by fun_prop))
  have hb (w : Fin (N + 1) ⊕ Unit → ℝ) (σ : R → ℝ^(N + 1) × ℝ) :
      |f (fun l => (σ l).1) * ∏ l, ψ l (S₀ w (σ l))| ≤
        |C| * M₀ ^ Fintype.card R * ∏ l, (1 + ‖σ l‖) ^ m := by
    have hf' := abs_comp_le_prod_of_injective hfb (g := Prod.fst) norm_fst_le injective_id σ
    have hp : |∏ l, ψ l (S₀ w (σ l))| ≤ M₀ ^ Fintype.card R :=
      Finset.univ.abs_prod_le_pow_card fun l _ => hM₀ l _
    rw [abs_mul, mul_right_comm]
    exact mul_le_mul hf' hp (abs_nonneg _) ((abs_nonneg _).trans hf')
  have hint := integrable_shcherbinaTirozziAuxCavity_shared (N := N) (M := M) (h := h) hκ r hrr
    ht0 ht1 hv.1 hv.2 q ρ hu hu0 hD₁ hm hb
  exact ⟨((measurePreserving_auxDisorder_to_shared r).integrable_comp
    hint.aestronglyMeasurable).2 hint,
    integral_shcherbinaTirozziAuxCavity_eq_shared r rBar t v q ρ u _ hint⟩

/-- **Continuity of `v ↦ ν_{t,v}(f ∏_l ψ_l(S_v^l))` on `[0, 1]`**, with the full disorder. -/
theorem continuousOn_integral_shcherbinaTirozziAuxCavity {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0)
    {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q ρ : ℝ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0) {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    {ψ : R → ℝ → ℝ} (hψ : ∀ l, Continuous (ψ l)) {M₀ : ℝ} (hM₀ : ∀ l x, |ψ l x| ≤ M₀)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) :
    ContinuousOn (fun v => ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
      f (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t v q ρ w (σ l))
      ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
      ∂auxLaw[N, M, r]) (Icc 0 1) :=
  (continuousOn_shcherbinaTirozziAuxCavity (N := N) (M := M) (h := h) hκ r hrr ht0 ht1 q ρ
    hu hu0 hD₁ ψ hψ hM₀ hf hfb).congr fun _ hv =>
      (integrable_and_integral_shcherbinaTirozziAuxCavity_eq_shared (N := N) (M := M) (h := h) hκ r
        hrr ht0 ht1 hv q ρ hu hu0 hD₁ (fun l => (hψ l).measurable) hM₀ hf hfb).2.symm

/-- **Talagrand, Lemma 3.2.8, with the full disorder:** `v ↦ ν_{t,v}(f ∏_l ψ_l(S_v^l))` is
differentiable on `(0, 1)`. If `c` bounds every average
`ν_{t,v}(|f| |R^t_{a,b} - (ρ if a = b else q)|)`, where `a, b` run over the `n` replicas of `f` and
two fresh ones, then the derivative is at most `(n + 1)² B ^ (n + 2) (n + 2)² c`. Here `B` is `1`
plus the sum of the bounds on `ψ`, `ψ'`, `ψ''`, `u'`, `u''`. -/
theorem exists_hasDerivAt_integral_shcherbinaTirozziAuxCavity_abs_le [DecidableEq R] {κ h : ℝ}
    (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q ≤ ρ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0) {D₁ D₂ : ℝ}
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    {ψ : R → ℝ → ℝ} (hψd : ∀ l, Differentiable ℝ (ψ l))
    (hψ₂d : ∀ l, Differentiable ℝ (deriv (ψ l))) {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ l x, |ψ l x| ≤ M₀)
    (hM₁ : ∀ l x, |deriv (ψ l) x| ≤ M₁) (hM₂ : ∀ l x, |deriv (deriv (ψ l)) x| ≤ M₂)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    {c : ℝ} (hc : ∀ a b : Option (Option R), ∫ w, ∫ σ : Option (Option R) → ℝ^(N + 1) × ℝ,
        |f fun l => (σ (some (some l))).1| *
          |cavOverlap[N, t, (σ a).1, (σ b).1] - if a = b then ρ else q|
        ∂(Measure.pi fun _ : Option (Option R) =>
          shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) ∂auxLaw[N, M, r] ≤ c) :
    ∃ d : ℝ, HasDerivAt (fun v => ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
        f (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t v q ρ w (σ l))
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r]) d v ∧
      |d| ≤ ((Fintype.card R : ℝ) + 1) ^ 2 *
        (1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|) ^ (Fintype.card R + 2) *
          (((Fintype.card R : ℝ) + 2) ^ 2 * c) := by
  obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_shcherbinaTirozziAuxCavity_abs_le (N := N) (M := M)
    (h := h) hκ r hrr ht0 ht1 hq hqρ hu hu₂ hu0 hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv
  refine ⟨d, hd.congr_of_eventuallyEq ?_, hdb.trans ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
    exact (integrable_and_integral_shcherbinaTirozziAuxCavity_eq_shared (N := N) (M := M) (h := h)
      hκ r hrr ht0 ht1 (Ioo_subset_Icc_self hs) q ρ hu hu0 hD₁
      (fun l => (hψd l).continuous.measurable) hM₀ hf hfb).2.symm
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => (?_ : _ ≤ c)).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_option]
    push_cast
    ring)
  obtain ⟨hFm, hFb⟩ := measurable_and_abs_mul_truncated_overlap_le ht0 ht1 hf hfb a b
    (if a = b then ρ else q)
  have h := (integrable_and_integral_shcherbinaTirozziAuxCavity_eq_shared (N := N) (M := M)
    (h := h) hκ r hrr ht0 ht1 (Ioo_subset_Icc_self hv) q ρ hu hu0 hD₁
    (ψ := fun _ _ => 1) (fun _ => measurable_const) (M₀ := 1) (by simp) hFm hFb).2
  simp only [Finset.prod_const_one, mul_one] at h
  exact h.trans_le (hc a b)

end SpinGlasses

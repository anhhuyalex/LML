/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import LeanMachineLearning.ForMathlib.Analysis.Calculus.Barbalat
import LeanMachineLearning.ForMathlib.Analysis.ODE.ForwardExistenceOfCompact
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MulLogSubMul
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Global stability of a primal-dual rate circuit

The circuit has a primal state `g` in a finite dimensional inner product space and finitely many
auxiliary rates `u i > 0`, each computing the ratio of a target `w i` to the affine form
`q i = r i + ⟪a i, g⟫`, with arbitrary time constants:

`τ₀ g' = ∑ i, u i • a i - b`,  `τ i (u i)' = w i - u i (r i + ⟪a i, g⟫)`.

At an equilibrium `(g⋆, u⋆)` the function
`τ₀ / 2 ‖g - g⋆‖² + ∑ i, τ i (u i - u⋆ i - u⋆ i log (u i / u⋆ i))` is a Lyapunov function with
derivative `-∑ i, w i (u i - u⋆ i)² / (u i u⋆ i)`. Hence the circuit is globally stable: it exists
for all time, every `u i` converges to `u⋆ i` and every `⟪a i, g⟫` to `⟪a i, g⋆⟫`.

This covers the circuits for maximum a posteriori inference under a Poisson likelihood of
J. A. Zavatone-Veth, P. Masset, W. L. Tong, J. D. Zak, V. N. Murthy and C. Pehlevan (2023),
Appendix I.3 of Zavatone-Veth's thesis, where only the linearization of a one-neuron case is
analyzed.

## Main results

* `PrimalDualCircuit.exists_solution`: global existence with positive rates and a nonincreasing
  Lyapunov function.
* `PrimalDualCircuit.exists_solution_tendsto`: global stability, convergence of the rates and of
  the affine forms.
-/

public section

open Set Filter Real MeasureTheory
open scoped Topology RealInnerProductSpace

namespace PrimalDualCircuit

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- **The Lyapunov identity** of the circuit, at a time where all rates are positive. -/
private lemma hasDerivAt_lyapunov {a : ι → E} {b gs : E} {r w us τ : ι → ℝ} {τ₀ t : ℝ}
    (hτ₀ : τ₀ ≠ 0) (hτ : ∀ i, τ i ≠ 0) (hus : ∀ i, 0 < us i)
    (heq : ∀ i, us i * (r i + ⟪a i, gs⟫) = w i) (hbal : ∑ i, us i • a i = b)
    {g : ℝ → E} {u : ℝ → ι → ℝ} (hu0 : ∀ i, 0 < u t i)
    (hg : HasDerivAt g (τ₀⁻¹ • (∑ i, u t i • a i - b)) t)
    (hu : ∀ i, HasDerivAt (fun s => u s i)
      ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))) t) :
    HasDerivAt (fun s => τ₀ / 2 * ‖g s - gs‖ ^ 2
        + ∑ i, τ i * (u s i - us i - us i * (log (u s i) - log (us i))))
      (-∑ i, w i * (u t i - us i) ^ 2 / (u t i * us i)) t := by
  have h1 := ((hg.sub_const gs).norm_sq).const_mul (τ₀ / 2)
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((((hu i).sub_const (us i)).sub
      ((((hu i).log (hu0 i).ne').sub_const (log (us i))).const_mul (us i))).const_mul (τ i))
  refine (h1.add h2).congr_deriv ?_
  have hg' : τ₀ / 2 * (2 * ⟪g t - gs, τ₀⁻¹ • (∑ i, u t i • a i - b)⟫)
      = ∑ i, (u t i - us i) * (⟪a i, g t⟫ - ⟪a i, gs⟫) := by
    have e : ∑ i, u t i • a i - b = ∑ i, (u t i - us i) • a i := by
      simp only [sub_smul, Finset.sum_sub_distrib, hbal]
    rw [e, inner_smul_right, inner_sum]
    have h : ∀ i, ⟪g t - gs, (u t i - us i) • a i⟫
        = (u t i - us i) * (⟪a i, g t⟫ - ⟪a i, gs⟫) := fun i => by
      rw [inner_smul_right, real_inner_comm, inner_sub_right]
    simp only [h]
    field_simp
  rw [hg', ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hui := (hu0 i).ne'
  have husi := (hus i).ne'
  have hτi := hτ i
  rw [← heq i]
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
/-- A sublevel set of the Lyapunov function bounds the primal state and confines every rate to a
compact interval of positive numbers. -/
private lemma exists_bounds_of_lyapunov_le {us τ : ι → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ : ∀ i, 0 < τ i) (hus : ∀ i, 0 < us i) (c : ℝ) :
    ∃ (ρ : ℝ) (δ R : ι → ℝ), (∀ i, 0 < δ i) ∧ ∀ (x : E) (u : ι → ℝ), (∀ i, 0 < u i) →
      τ₀ / 2 * ‖x‖ ^ 2 + ∑ i, τ i * (u i - us i - us i * (log (u i) - log (us i))) ≤ c →
      ‖x‖ ≤ ρ ∧ ∀ i, u i ∈ Icc (δ i) (R i) := by
  set B : ι → ℝ := fun i => us i * log (us i) - us i - c / τ i with hB
  refine ⟨√(2 * c / τ₀), fun i => exp (B i / us i),
    fun i => 2 * (us i * log (us i / (1 / 2)) - us i - B i) / 1,
    fun i => exp_pos _, fun x u hu h => ?_⟩
  have hterm : ∀ i, 0 ≤ τ i * (u i - us i - us i * (log (u i) - log (us i))) := fun i => by
    have h := mul_log_sub_mul_le (hus i).le one_pos (hu i)
    rw [div_one] at h
    exact mul_nonneg (hτ i).le (by linarith)
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm i
  constructor
  · refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hτ₀]
    linarith
  intro i
  have hi : u i - us i - us i * (log (u i) - log (us i)) ≤ c / τ i := by
    rw [le_div_iff₀' (hτ i)]
    have h1 := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
    have h2 : 0 ≤ τ₀ / 2 * ‖x‖ ^ 2 := by positivity
    linarith
  have hBi : B i ≤ us i * log (u i) - u i := by
    simp only [hB]
    linarith [mul_sub (us i) (log (u i)) (log (us i))]
  exact mem_Icc_of_le_mul_log_sub_mul (hus i) one_pos (hu i) (by rwa [one_mul])

/-- The sublevel sets of the Lyapunov function in the states with positive rates are compact. -/
private lemma isCompact_sublevel [FiniteDimensional ℝ E] {gs : E} {us τ : ι → ℝ} {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ : ∀ i, 0 < τ i) (hus : ∀ i, 0 < us i) (c : ℝ) :
    IsCompact {p : E × (ι → ℝ) | p ∈ univ ×ˢ univ.pi (fun _ : ι => Ioi (0 : ℝ)) ∧
      τ₀ / 2 * ‖p.1 - gs‖ ^ 2
        + ∑ i, τ i * (p.2 i - us i - us i * (log (p.2 i) - log (us i))) ≤ c} := by
  set V : E × (ι → ℝ) → ℝ := fun p => τ₀ / 2 * ‖p.1 - gs‖ ^ 2
    + ∑ i, τ i * (p.2 i - us i - us i * (log (p.2 i) - log (us i))) with hV
  obtain ⟨ρ, δ, R, hδ, hb⟩ := exists_bounds_of_lyapunov_le (E := E) hτ₀ hτ hus c
  set C := Metric.closedBall gs ρ ×ˢ univ.pi fun i => Icc (δ i) (R i) with hC
  have hCc : IsCompact C :=
    (isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hpos : ∀ p ∈ C, ∀ i, 0 < p.2 i := fun p hp i => (hδ i).trans_le (hp.2 i (mem_univ _)).1
  have hVc : ContinuousOn V C := by
    refine ContinuousOn.add (by fun_prop) (continuousOn_finsetSum _ fun i _ => ?_)
    have hc : ContinuousOn (fun p : E × (ι → ℝ) => p.2 i) C := by fun_prop
    exact continuousOn_const.mul ((hc.sub continuousOn_const).sub (continuousOn_const.mul
      ((hc.log fun p hp => (hpos p hp i).ne').sub continuousOn_const)))
  have hKC : {p : E × (ι → ℝ) | p ∈ univ ×ˢ univ.pi (fun _ : ι => Ioi (0 : ℝ)) ∧ V p ≤ c}
      = C ∩ V ⁻¹' Iic c := by
    ext p
    refine ⟨fun hp => ?_, fun hp => ⟨⟨mem_univ _, fun i _ => hpos p hp.1 i⟩, hp.2⟩⟩
    obtain ⟨h1, h2⟩ := hb (p.1 - gs) p.2 (fun i => hp.1.2 i (mem_univ _)) hp.2
    exact ⟨⟨mem_closedBall_iff_norm.2 h1, fun i _ => h2 i⟩, hp.2⟩
  change IsCompact {p : E × (ι → ℝ) | p ∈ univ ×ˢ univ.pi (fun _ : ι => Ioi (0 : ℝ)) ∧ V p ≤ c}
  rw [hKC]
  exact hCc.of_isClosed_subset (hVc.preimage_isClosed_of_isClosed hCc.isClosed isClosed_Iic)
    inter_subset_left

/-- **Global existence of the circuit.** From any state with positive rates there is a solution on
`[0, ∞)` whose rates stay positive, along which the Lyapunov function does not exceed its initial
value. -/
theorem exists_solution [FiniteDimensional ℝ E] {a : ι → E} {b gs : E} {r w us τ : ι → ℝ}
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ : ∀ i, 0 < τ i) (hw : ∀ i, 0 ≤ w i) (hus : ∀ i, 0 < us i)
    (heq : ∀ i, us i * (r i + ⟪a i, gs⟫) = w i) (hbal : ∑ i, us i • a i = b)
    (g₀ : E) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ∃ (g : ℝ → E) (u : ℝ → ι → ℝ), g 0 = g₀ ∧ u 0 = u₀ ∧ ∀ t, 0 ≤ t → (∀ i, 0 < u t i) ∧
      HasDerivAt g (τ₀⁻¹ • (∑ i, u t i • a i - b)) t ∧
      (∀ i, HasDerivAt (fun s => u s i)
        ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))) t) ∧
      τ₀ / 2 * ‖g t - gs‖ ^ 2 + ∑ i, τ i * (u t i - us i - us i * (log (u t i) - log (us i)))
        ≤ τ₀ / 2 * ‖g₀ - gs‖ ^ 2
          + ∑ i, τ i * (u₀ i - us i - us i * (log (u₀ i) - log (us i))) := by
  set F : E × (ι → ℝ) → E × (ι → ℝ) := fun p => (τ₀⁻¹ • (∑ i, p.2 i • a i - b),
    fun i => (τ i)⁻¹ * (w i - p.2 i * (r i + ⟪a i, p.1⟫))) with hF
  set V : E × (ι → ℝ) → ℝ := fun p => τ₀ / 2 * ‖p.1 - gs‖ ^ 2
    + ∑ i, τ i * (p.2 i - us i - us i * (log (p.2 i) - log (us i))) with hV
  set D : Set (E × (ι → ℝ)) := univ ×ˢ univ.pi fun _ => Ioi 0 with hD
  have hDo : IsOpen D := isOpen_univ.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  have hmemD : ∀ p : E × (ι → ℝ), p ∈ D ↔ ∀ i, 0 < p.2 i := fun p => by
    simp [hD, Set.mem_pi]
  have hc2 : ∀ i, ContDiff ℝ 1 fun p : E × (ι → ℝ) => p.2 i := fun i =>
    contDiff_pi.1 contDiff_snd i
  have hsm : ContDiff ℝ 1 F := by
    refine (contDiff_const.smul (ContDiff.sub (ContDiff.sum fun i _ => ?_) contDiff_const)).prodMk
      (contDiff_pi.2 fun i => ?_)
    · exact (hc2 i).smul contDiff_const
    · exact contDiff_const.mul (contDiff_const.sub ((hc2 i).mul
        (contDiff_const.add (contDiff_const.inner ℝ contDiff_fst))))
  have hcomp : ∀ {z : ℝ → E × (ι → ℝ)} {t : ℝ}, HasDerivAt z (F (z t)) t → z t ∈ D →
      HasDerivAt (fun s => V (z s)) (-∑ i, w i * ((z t).2 i - us i) ^ 2 / ((z t).2 i * us i)) t :=
    fun {z t} hz hzD => hasDerivAt_lyapunov hτ₀.ne' (fun i => (hτ i).ne') hus heq hbal
      (g := fun s => (z s).1) (u := fun s => (z s).2) ((hmemD _).1 hzD) hz.fst
      fun i => hasDerivAt_pi.1 hz.snd i
  set K := {p | p ∈ D ∧ V p ≤ V (g₀, u₀)} with hK
  have hKc : IsCompact K := isCompact_sublevel hτ₀ hτ hus (V (g₀, u₀))
  have hp₀ : (g₀, u₀) ∈ D := (hmemD _).2 hu₀
  obtain ⟨z, hz0, hz⟩ := exists_forall_nonneg_hasDerivAt_of_isCompact hDo
    hsm.locallyLipschitz.locallyLipschitzOn hKc (fun p hp => hp.1) hp₀ fun z t ht h0 hsol => by
      have hanti : AntitoneOn (fun s => V (z s)) (Icc 0 t) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (fun s hs => (hcomp (hsol s hs).2 (hsol s hs).1).continuousAt.continuousWithinAt)
          (fun s hs => (hcomp (hsol s (interior_subset hs)).2
            (hsol s (interior_subset hs)).1).hasDerivWithinAt) fun s hs => by
          have hs' := (hmemD _).1 (hsol s (interior_subset hs)).1
          exact neg_nonpos.2 (Finset.sum_nonneg fun i _ => div_nonneg
            (mul_nonneg (hw i) (sq_nonneg _)) (mul_nonneg (hs' i).le (hus i).le))
      have h := hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
      exact ⟨(hsol t (right_mem_Icc.2 ht)).1, by simpa only [h0] using h⟩
  refine ⟨fun t => (z t).1, fun t => (z t).2, congrArg Prod.fst hz0, congrArg Prod.snd hz0,
    fun t ht => ?_⟩
  obtain ⟨hzK, hzd⟩ := hz t ht
  exact ⟨(hmemD _).1 hzK.1, hzd.fst, fun i => hasDerivAt_pi.1 hzd.snd i, hzK.2⟩

/-- A function which is differentiable on `[0, ∞)` with bounded derivative is uniformly
continuous there. -/
private lemma uniformContinuousOn_Ici_of_bounded_deriv {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (f' t) t) (hC : ∀ t ∈ Ici (0 : ℝ), |f' t| ≤ C) :
    UniformContinuousOn f (Ici 0) := by
  refine (Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := C.toNNReal) (convex_Ici 0)
    (fun t ht => (hf t ht).hasDerivWithinAt) fun t ht => ?_).uniformContinuousOn
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C ((abs_nonneg _).trans (hC t ht))]
  exact hC t ht

/-- **The rates of the circuit converge.** Along a solution with rates confined to compact intervals
of positive numbers and a bounded primal state, every `u i` tends to `u⋆ i`. -/
private lemma tendsto_rates {a : ι → E} {b gs : E} {r w us τ δ R : ι → ℝ} {τ₀ ρ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ : ∀ i, 0 < τ i) (hw : ∀ i, 0 < w i) (hus : ∀ i, 0 < us i)
    (heq : ∀ i, us i * (r i + ⟪a i, gs⟫) = w i) (hbal : ∑ i, us i • a i = b) (hδ : ∀ i, 0 < δ i)
    {g : ℝ → E} {u : ℝ → ι → ℝ} (hbox : ∀ t, 0 ≤ t → ‖g t - gs‖ ≤ ρ ∧ ∀ i, u t i ∈ Icc (δ i) (R i))
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (τ₀⁻¹ • (∑ i, u t i • a i - b)) t)
    (hu : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => u s i)
      ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))) t) (i : ι)
    {C : ℝ} (hC : ∀ t, 0 ≤ t → |(τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))| ≤ C) :
    Tendsto (fun t => u t i) atTop (𝓝 (us i)) := by
  have hpos : ∀ t, 0 ≤ t → ∀ j, 0 < u t j := fun t ht j => (hδ j).trans_le ((hbox t ht).2 j).1
  set d : ℝ → ℝ := fun t => ∑ j, w j * (u t j - us j) ^ 2 / (u t j * us j) with hd
  have hdnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ d t := fun t ht => Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (hw j).le (sq_nonneg _)) (mul_nonneg (hpos t ht j).le (hus j).le)
  have hint : IntegrableOn d (Ioi 0) := by
    refine integrableOn_Ioi_of_hasDerivAt_neg (m := 0) (fun t ht => hasDerivAt_lyapunov hτ₀.ne'
      (fun j => (hτ j).ne') hus heq hbal (hpos t ht) (hg t ht) (hu t ht)) hdnn fun t ht => ?_
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (hτ j).le ?_)
    have h := mul_log_sub_mul_le (hus j).le one_pos (hpos t ht j)
    rw [div_one] at h
    linarith
  set f : ℝ → ℝ := fun t => (u t i - us i) ^ 2 with hf
  have hfd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f
      (2 * (u t i - us i) * ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫)))) t := fun t ht => by
    simpa [hf] using ((hu t ht i).sub_const (us i)).fun_pow 2
  have hfuc : UniformContinuousOn f (Ici 0) := by
    refine uniformContinuousOn_Ici_of_bounded_deriv (C := 2 * (R i + us i) * C) hfd fun t ht => ?_
    have h1 : |u t i - us i| ≤ R i + us i := by
      have h := (hbox t ht).2 i
      exact abs_le.2 ⟨by linarith [h.1, h.2, hδ i], by linarith [h.2, hus i]⟩
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) (hC t ht) (abs_nonneg _)
      (mul_nonneg zero_le_two ((abs_nonneg _).trans h1))
  have hRpos : 0 < R i := (hpos 0 le_rfl i).trans_le ((hbox 0 le_rfl).2 i).2
  have hfint : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono' (hint.const_mul (R i * us i / w i))
      ((hfuc.continuousOn.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_)
    have h1 : w i * f t / (u t i * us i) ≤ d t :=
      Finset.single_le_sum (f := fun j => w j * (u t j - us j) ^ 2 / (u t j * us j))
        (fun j _ => div_nonneg (mul_nonneg (hw j).le (sq_nonneg _))
          (mul_nonneg (hpos t ht.le j).le (hus j).le)) (Finset.mem_univ i)
    rw [Real.norm_of_nonneg (sq_nonneg _), div_mul_eq_mul_div, le_div_iff₀ (hw i)]
    rw [div_le_iff₀ (mul_pos (hpos t ht.le i) (hus i))] at h1
    refine (mul_comm _ _).trans_le (h1.trans ?_)
    rw [mul_comm (R i * us i)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((hbox t ht.le).2 i).2 (hus i).le) (hdnn t ht.le)
  have h0 := tendsto_zero_of_uniformContinuousOn_of_integrableOn_Ioi hfuc hfint
  have h1 := h0.sqrt
  simp only [hf, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h1
  exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 h1)

/-- **Convergence of the affine forms.** If moreover the velocities of the primal state and of the
rates are bounded, every `⟪a i, g⟫` tends to its equilibrium value. -/
private lemma tendsto_affine {a : ι → E} {b gs : E} {r w us τ R : ι → ℝ} {τ₀ : ℝ}
    (hus : ∀ i, 0 < us i) (heq : ∀ i, us i * (r i + ⟪a i, gs⟫) = w i)
    {g : ℝ → E} {u : ℝ → ι → ℝ}
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (τ₀⁻¹ • (∑ i, u t i • a i - b)) t)
    (hu : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => u s i)
      ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))) t) (i : ι) (hτ : τ i ≠ 0)
    {C Q G : ℝ} (hR : ∀ t, 0 ≤ t → |u t i| ≤ R i)
    (hC : ∀ t, 0 ≤ t → |(τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))| ≤ C)
    (hQ : ∀ t, 0 ≤ t → |r i + ⟪a i, g t⟫| ≤ Q)
    (hG : ∀ t, 0 ≤ t → |⟪a i, τ₀⁻¹ • (∑ j, u t j • a j - b)⟫| ≤ G)
    (hlim : Tendsto (fun t => u t i) atTop (𝓝 (us i))) :
    Tendsto (fun t => ⟪a i, g t⟫) atTop (𝓝 ⟪a i, gs⟫) := by
  set u' : ℝ → ℝ := fun t => (τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫)) with hu'
  have hq : ∀ t, 0 ≤ t → HasDerivAt (fun s => r i + ⟪a i, g s⟫)
      ⟪a i, τ₀⁻¹ • (∑ j, u t j • a j - b)⟫ t := fun t ht => by
    simpa using ((hasDerivAt_const t (a i)).inner ℝ (hg t ht)).const_add (r i)
  have huc : UniformContinuousOn u' (Ici 0) := by
    refine uniformContinuousOn_Ici_of_bounded_deriv (C := |(τ i)⁻¹| * (C * Q + R i * G))
      (f' := fun t => (τ i)⁻¹ * -(u' t * (r i + ⟪a i, g t⟫)
        + u t i * ⟪a i, τ₀⁻¹ • (∑ j, u t j • a j - b)⟫))
      (fun t ht => (((hu t ht i).mul (hq t ht)).const_sub (w i)).const_mul _) fun t ht => ?_
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul (hC t ht) (hQ t ht) (abs_nonneg _) ((abs_nonneg _).trans (hC t ht))
    · rw [abs_mul]
      exact mul_le_mul (hR t ht) (hG t ht) (abs_nonneg _) ((abs_nonneg _).trans (hR t ht))
  have h0 : Tendsto u' atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_uniformContinuousOn (a := 0) (fun t ht => hu t ht i) huc hlim
  have hprod : Tendsto (fun t => u t i * (r i + ⟪a i, g t⟫)) atTop (𝓝 (w i)) := by
    have h := (tendsto_const_nhds (x := w i)).sub (h0.const_mul (τ i))
    simp only [hu', mul_inv_cancel_left₀ hτ, sub_sub_cancel, mul_zero, sub_zero] at h
    exact h
  have hdiv := hprod.div hlim (hus i).ne'
  have e : w i / us i = r i + ⟪a i, gs⟫ := by
    rw [← heq i, mul_div_cancel_left₀ _ (hus i).ne']
  rw [e] at hdiv
  have h : Tendsto (fun t => r i + ⟪a i, g t⟫) atTop (𝓝 (r i + ⟪a i, gs⟫)) := by
    refine hdiv.congr' ?_
    filter_upwards [hlim.eventually (eventually_gt_nhds (hus i))] with t ht
    rw [Pi.div_apply, mul_div_cancel_left₀ _ ht.ne']
  simpa using h.sub_const (r i)

/-- **Global stability of the circuit.** If it has an equilibrium with positive rates and positive
targets, then from every state with positive rates it has a solution on `[0, ∞)` with positive
rates, along which every rate tends to its equilibrium value and every `⟪a i, g⟫` to
`⟪a i, g⋆⟫`. The time constants are arbitrary. -/
theorem exists_solution_tendsto [FiniteDimensional ℝ E] {a : ι → E} {b gs : E}
    {r w us τ : ι → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ : ∀ i, 0 < τ i) (hw : ∀ i, 0 < w i)
    (hus : ∀ i, 0 < us i) (heq : ∀ i, us i * (r i + ⟪a i, gs⟫) = w i)
    (hbal : ∑ i, us i • a i = b) (g₀ : E) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ∃ (g : ℝ → E) (u : ℝ → ι → ℝ), g 0 = g₀ ∧ u 0 = u₀ ∧
      (∀ t, 0 ≤ t → (∀ i, 0 < u t i) ∧
        HasDerivAt g (τ₀⁻¹ • (∑ i, u t i • a i - b)) t ∧
        ∀ i, HasDerivAt (fun s => u s i)
          ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))) t) ∧
      (∀ i, Tendsto (fun t => u t i) atTop (𝓝 (us i))) ∧
      ∀ i, Tendsto (fun t => ⟪a i, g t⟫) atTop (𝓝 ⟪a i, gs⟫) := by
  obtain ⟨g, u, hg0, hu0, h⟩ := exists_solution hτ₀ hτ (fun i => (hw i).le) hus heq hbal g₀ hu₀
  obtain ⟨ρ, δ, R, hδ, hb⟩ := exists_bounds_of_lyapunov_le (E := E) hτ₀ hτ hus
    (τ₀ / 2 * ‖g₀ - gs‖ ^ 2 + ∑ i, τ i * (u₀ i - us i - us i * (log (u₀ i) - log (us i))))
  have hbox : ∀ t, 0 ≤ t → ‖g t - gs‖ ≤ ρ ∧ ∀ i, u t i ∈ Icc (δ i) (R i) := fun t ht =>
    hb _ _ (h t ht).1 (h t ht).2.2.2
  set G := τ₀⁻¹ * (∑ i, R i * ‖a i‖ + ‖b‖) with hG
  have habs : ∀ t, 0 ≤ t → ∀ i, |u t i| ≤ R i := fun t ht i => by
    rw [abs_of_pos ((h t ht).1 i)]
    exact ((hbox t ht).2 i).2
  have hvel : ∀ t, 0 ≤ t → ‖τ₀⁻¹ • (∑ i, u t i • a i - b)‖ ≤ G := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ₀.le)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) _)) (inv_nonneg.2 hτ₀.le)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (habs t ht i) (norm_nonneg _)
  set Q : ι → ℝ := fun i => |r i| + ‖a i‖ * (ρ + ‖gs‖) with hQdef
  have hQ : ∀ i t, 0 ≤ t → |r i + ⟪a i, g t⟫| ≤ Q i := fun i t ht => by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))
    exact (norm_le_norm_sub_add _ _).trans (add_le_add (hbox t ht).1 le_rfl)
  set C : ι → ℝ := fun i => |(τ i)⁻¹| * (|w i| + R i * Q i) with hCdef
  have hC : ∀ i t, 0 ≤ t → |(τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))| ≤ C i := by
    intro i t ht
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl ?_)) (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_mul (habs t ht i) (hQ i t ht) (abs_nonneg _) ((abs_nonneg _).trans (habs t ht i))
  have hsol : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => u s i)
      ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))) t := fun t ht => (h t ht).2.2.1
  have hlim : ∀ i, Tendsto (fun t => u t i) atTop (𝓝 (us i)) := fun i =>
    tendsto_rates hτ₀ hτ hw hus heq hbal hδ hbox (fun t ht => (h t ht).2.1) hsol i (hC i)
  refine ⟨g, u, hg0, hu0, fun t ht => ⟨(h t ht).1, (h t ht).2.1, hsol t ht⟩, hlim, fun i => ?_⟩
  refine tendsto_affine hus heq (fun t ht => (h t ht).2.1) hsol i (hτ i).ne'
    (G := ‖a i‖ * G) (fun t ht => habs t ht i) (hC i) (hQ i) (fun t ht => ?_) (hlim i)
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hvel t ht) (norm_nonneg _))

end PrimalDualCircuit

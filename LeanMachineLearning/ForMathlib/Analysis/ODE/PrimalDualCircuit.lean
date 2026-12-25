/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.ODE.Gronwall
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
auxiliary rates `u i > 0`, each computing the ratio of a target `w i ≥ 0` to the affine form
`q i = r i + ⟪a i, g⟫`, with arbitrary time constants:

`τ₀ g' = ∑ i, u i • a i - b`,  `τ i (u i)' = w i - u i (r i + ⟪a i, g⟫)`.

At an equilibrium `(g⋆, u⋆)` the function
`τ₀ / 2 ‖g - g⋆‖² + ∑ i, τ i (u i - u⋆ i - u⋆ i log (u i / u⋆ i))` is a Lyapunov function with
derivative `-∑ i, c i (u i - u⋆ i)² / u i`, where `c i = r i + ⟪a i, g⋆⟫ > 0`. Hence the circuit is
globally asymptotically stable: it exists for all time, every `u i` converges to `u⋆ i`,
`⟪a i, g⟫` converges to `⟪a i, g⋆⟫` when the target `w i` is positive, and solutions starting near
the equilibrium stay near it. Targets may vanish.

This covers the circuits for maximum a posteriori inference under a Poisson likelihood of
J. A. Zavatone-Veth, P. Masset, W. L. Tong, J. D. Zak, V. N. Murthy and C. Pehlevan (2023),
Appendix I.3 of Zavatone-Veth's thesis, where only the linearization of a one-neuron case is
analyzed.

## Main results

* `PrimalDualCircuit.exists_solution`: global existence with positive rates and a nonincreasing
  Lyapunov function.
* `PrimalDualCircuit.exists_solution_tendsto`: global stability, convergence of the rates and of
  the affine forms.
* `PrimalDualCircuit.exists_solution_stable`: Lyapunov stability of the equilibrium.
-/

public section

open Set Filter Real MeasureTheory
open scoped Topology RealInnerProductSpace

namespace PrimalDualCircuit

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- **The Lyapunov identity** of the circuit, at a time where all rates are positive. -/
private lemma hasDerivAt_lyapunov {a : ι → E} {b gs : E} {r w us τ : ι → ℝ} {τ₀ t : ℝ}
    (hτ₀ : τ₀ ≠ 0) (hτ : ∀ i, τ i ≠ 0)
    (heq : ∀ i, us i * (r i + ⟪a i, gs⟫) = w i) (hbal : ∑ i, us i • a i = b)
    {g : ℝ → E} {u : ℝ → ι → ℝ} (hu0 : ∀ i, 0 < u t i)
    (hg : HasDerivAt g (τ₀⁻¹ • (∑ i, u t i • a i - b)) t)
    (hu : ∀ i, HasDerivAt (fun s => u s i)
      ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))) t) :
    HasDerivAt (fun s => τ₀ / 2 * ‖g s - gs‖ ^ 2
        + ∑ i, τ i * (u s i - us i - us i * (log (u s i) - log (us i))))
      (-∑ i, (r i + ⟪a i, gs⟫) * (u t i - us i) ^ 2 / u t i) t := by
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
  have hτi := hτ i
  rw [← heq i]
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
/-- A sublevel set of the Lyapunov function bounds the primal state and confines every rate to a
compact interval, which avoids `0` when the equilibrium rate does. -/
private lemma exists_bounds_of_lyapunov_le {us τ : ι → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ : ∀ i, 0 < τ i) (hus : ∀ i, 0 ≤ us i) (c : ℝ) :
    ∃ (ρ : ℝ) (δ R : ι → ℝ), (∀ i, us i ≠ 0 → 0 < δ i) ∧ ∀ (x : E) (u : ι → ℝ), (∀ i, 0 ≤ u i) →
      (∀ i, us i ≠ 0 → 0 < u i) →
      τ₀ / 2 * ‖x‖ ^ 2 + ∑ i, τ i * (u i - us i - us i * (log (u i) - log (us i))) ≤ c →
      ‖x‖ ≤ ρ ∧ ∀ i, u i ∈ Icc (δ i) (R i) := by
  classical
  set B : ι → ℝ := fun i => us i * log (us i) - us i - c / τ i with hB
  refine ⟨√(2 * c / τ₀), fun i => if us i = 0 then 0 else exp (B i / us i),
    fun i => if us i = 0 then c / τ i
      else 2 * (us i * log (us i / (1 / 2)) - us i - B i) / 1,
    fun i hi => by simpa [hi] using exp_pos _, fun x u hu hu' h => ?_⟩
  have hterm : ∀ i, 0 ≤ τ i * (u i - us i - us i * (log (u i) - log (us i))) := fun i => by
    refine mul_nonneg (hτ i).le ?_
    rcases eq_or_ne (us i) 0 with h0 | h0
    · simpa [h0] using hu i
    have h := mul_log_sub_mul_le (hus i) one_pos (hu' i h0)
    rw [div_one] at h
    linarith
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
  rcases eq_or_ne (us i) 0 with h0 | h0
  · simp only [h0, ↓reduceIte, mem_Icc]
    exact ⟨hu i, by simpa [h0] using hi⟩
  have hBi : B i ≤ us i * log (u i) - u i := by
    simp only [hB]
    linarith [mul_sub (us i) (log (u i)) (log (us i))]
  simp only [h0, ↓reduceIte]
  exact mem_Icc_of_le_mul_log_sub_mul ((hus i).lt_of_ne' h0) one_pos (hu' i h0) (by rwa [one_mul])

/-- The sublevel sets of the Lyapunov function in the states with positive rates are compact. -/
private lemma isCompact_sublevel [FiniteDimensional ℝ E] {gs : E} {us τ : ι → ℝ} {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ : ∀ i, 0 < τ i) (hus : ∀ i, 0 ≤ us i) (c : ℝ) :
    IsCompact {p : E × (ι → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ (∀ i, us i ≠ 0 → 0 < p.2 i) ∧
      τ₀ / 2 * ‖p.1 - gs‖ ^ 2
        + ∑ i, τ i * (p.2 i - us i - us i * (log (p.2 i) - log (us i))) ≤ c} := by
  set V : E × (ι → ℝ) → ℝ := fun p => τ₀ / 2 * ‖p.1 - gs‖ ^ 2
    + ∑ i, τ i * (p.2 i - us i - us i * (log (p.2 i) - log (us i))) with hV
  obtain ⟨ρ, δ, R, hδ, hb⟩ := exists_bounds_of_lyapunov_le (E := E) hτ₀ hτ hus c
  set C := Metric.closedBall gs ρ ×ˢ univ.pi fun i => Icc (δ i) (R i) with hC
  have hCc : IsCompact C :=
    (isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hpos : ∀ p ∈ C, ∀ i, us i ≠ 0 → 0 < p.2 i := fun p hp i hi =>
    (hδ i hi).trans_le (hp.2 i (mem_univ _)).1
  have hVc : ContinuousOn V C := by
    refine ContinuousOn.add (by fun_prop) (continuousOn_finsetSum _ fun i _ => ?_)
    have hc : ContinuousOn (fun p : E × (ι → ℝ) => p.2 i) C := by fun_prop
    refine continuousOn_const.mul ((hc.sub continuousOn_const).sub ?_)
    rcases eq_or_ne (us i) 0 with h0 | h0
    · simpa [h0] using continuousOn_const
    exact continuousOn_const.mul ((hc.log fun p hp => (hpos p hp i h0).ne').sub
      continuousOn_const)
  have hKC : {p : E × (ι → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ (∀ i, us i ≠ 0 → 0 < p.2 i) ∧ V p ≤ c}
      = C ∩ V ⁻¹' Iic c ∩ {p | ∀ i, 0 ≤ p.2 i} := by
    ext p
    refine ⟨fun hp => ?_, fun hp => ⟨hp.2, hpos p hp.1.1, hp.1.2⟩⟩
    obtain ⟨h1, h2⟩ := hb (p.1 - gs) p.2 hp.1 hp.2.1 hp.2.2
    exact ⟨⟨⟨mem_closedBall_iff_norm.2 h1, fun i _ => h2 i⟩, hp.2.2⟩, hp.1⟩
  have hcl : IsClosed {p : E × (ι → ℝ) | ∀ i, 0 ≤ p.2 i} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  change IsCompact {p : E × (ι → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ (∀ i, us i ≠ 0 → 0 < p.2 i) ∧ V p ≤ c}
  rw [hKC]
  exact (hCc.of_isClosed_subset (hVc.preimage_isClosed_of_isClosed hCc.isClosed isClosed_Iic)
    inter_subset_left).inter_right hcl

omit [Fintype ι] [InnerProductSpace ℝ E] in
/-- The states in which every rate with a nonzero equilibrium value is positive form an open set. -/
private lemma isOpen_setOf_pos_of_ne [Finite ι] (us : ι → ℝ) :
    IsOpen {p : E × (ι → ℝ) | ∀ i, us i ≠ 0 → 0 < p.2 i} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (by fun_prop)

/-- A solution of a scalar linear equation `y' = k y` with continuous coefficient which starts
positive stays positive. -/
private lemma pos_of_hasDerivAt_mul {y k : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hk : ContinuousOn k (Icc 0 t)) (hy : ∀ s ∈ Icc 0 t, HasDerivAt y (k s * y s) s)
    (h0 : 0 < y 0) : 0 < y t := by
  have hyc : ContinuousOn y (Icc 0 t) := HasDerivAt.continuousOn hy
  by_contra h
  obtain ⟨s, hs, hys⟩ := intermediate_value_Icc' ht hyc ⟨not_lt.1 h, h0.le⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun x => y (s - x))
    (f' := fun x => -(k (s - x) * y (s - x))) (a := 0) (b := s) (K := C)
    (hyc.comp (by fun_prop) fun x hx => hsub ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun x hx => by
      have hd := hy (s - x) (hsub ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      exact (hd.comp_const_sub s x).hasDerivWithinAt)
    (by simpa using hys) (fun x hx => by
      rw [norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hC _ (hsub ⟨by linarith [hx.2], by linarith [hx.1]⟩)) (norm_nonneg _))
  have h1 := hzero s ⟨hs.1, le_rfl⟩
  rw [sub_self] at h1
  exact h0.ne' h1

omit [Fintype ι] in
/-- A rate of the circuit which starts positive stays positive: for a nonzero target this is part of
the assumption, and for a zero target the rate solves a linear equation. -/
private lemma pos_of_rate_eq {a : ι → E} {r : ι → ℝ} {i : ι} {g : ℝ → E} {u : ℝ → ι → ℝ}
    {w κ s t : ℝ} (hs : s ∈ Icc 0 t) (hg : ContinuousOn g (Icc 0 t))
    (hu : ∀ x ∈ Icc 0 t, HasDerivAt (fun y => u y i)
      (κ * (w - u x i * (r i + ⟪a i, g x⟫))) x)
    (h0 : 0 < u 0 i) (hw : w ≠ 0 → 0 < u s i) : 0 < u s i := by
  rcases eq_or_ne w 0 with hw0 | hw0
  swap
  · exact hw hw0
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hgs : ContinuousOn g (Icc 0 s) := hg.mono hsub
  refine pos_of_hasDerivAt_mul (y := fun x => u x i) (k := fun x => -(κ * (r i + ⟪a i, g x⟫)))
    hs.1 (by fun_prop) (fun x hx => ?_) h0
  refine (hu x (hsub hx)).congr_deriv ?_
  simp only [hw0]
  ring

/-- **Global existence of the circuit.** Let the affine forms be positive at an equilibrium. From
any
state with positive rates there is a solution on `[0, ∞)` whose rates stay positive, along which the
Lyapunov function does not exceed its initial value. -/
theorem exists_solution [FiniteDimensional ℝ E] {a : ι → E} {b gs : E} {r w us τ : ι → ℝ}
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ : ∀ i, 0 < τ i) (hc : ∀ i, 0 < r i + ⟪a i, gs⟫)
    (hus : ∀ i, 0 ≤ us i) (heq : ∀ i, us i * (r i + ⟪a i, gs⟫) = w i)
    (hbal : ∑ i, us i • a i = b) (g₀ : E) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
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
  set D : Set (E × (ι → ℝ)) := {p | ∀ i, us i ≠ 0 → 0 < p.2 i} with hD
  have hDo : IsOpen D := isOpen_setOf_pos_of_ne us
  have hc2 : ∀ i, ContDiff ℝ 1 fun p : E × (ι → ℝ) => p.2 i := fun i =>
    contDiff_pi.1 contDiff_snd i
  have hsm : ContDiff ℝ 1 F := by
    refine (contDiff_const.smul (ContDiff.sub (ContDiff.sum fun i _ => ?_) contDiff_const)).prodMk
      (contDiff_pi.2 fun i => ?_)
    exacts [(hc2 i).smul contDiff_const, contDiff_const.mul (contDiff_const.sub ((hc2 i).mul
        (contDiff_const.add (contDiff_const.inner ℝ contDiff_fst))))]
  have hcomp : ∀ {z : ℝ → E × (ι → ℝ)} {t : ℝ}, HasDerivAt z (F (z t)) t →
      (∀ i, 0 < (z t).2 i) → HasDerivAt (fun s => V (z s))
        (-∑ i, (r i + ⟪a i, gs⟫) * ((z t).2 i - us i) ^ 2 / (z t).2 i) t :=
    fun {z t} hz hzp => hasDerivAt_lyapunov hτ₀.ne' (fun i => (hτ i).ne') heq hbal
      (g := fun s => (z s).1) (u := fun s => (z s).2) hzp hz.fst fun i => hasDerivAt_pi.1 hz.snd i
  have hposz : ∀ (z : ℝ → E × (ι → ℝ)) (t : ℝ), z 0 = (g₀, u₀) →
      (∀ s ∈ Icc 0 t, z s ∈ D ∧ HasDerivAt z (F (z s)) s) → ∀ s ∈ Icc 0 t, ∀ i,
        0 < (z s).2 i := fun z t h0 hsol s hs i =>
    pos_of_rate_eq (a := a) (r := r) (w := w i) (i := i) (κ := (τ i)⁻¹) hs
      (HasDerivAt.continuousOn fun x hx => (hsol x hx).2).fst
      (fun x hx => hasDerivAt_pi.1 (hsol x hx).2.snd i) (by simpa [h0] using hu₀ i)
      fun hw => (hsol s hs).1 i fun hi => by
        exact hw (by rw [← heq i, hi, zero_mul])
  set K := {p : E × (ι → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ (∀ i, us i ≠ 0 → 0 < p.2 i) ∧
    V p ≤ V (g₀, u₀)} with hK
  obtain ⟨z, hz0, hz⟩ := exists_forall_nonneg_hasDerivAt_of_isCompact hDo
    hsm.locallyLipschitz.locallyLipschitzOn (isCompact_sublevel hτ₀ hτ hus (V (g₀, u₀)))
    (fun p hp => hp.2.1) (w₀ := (g₀, u₀)) (fun i _ => hu₀ i)
    fun z t ht h0 hsol => by
      have hpos := hposz z t h0 hsol
      have hanti : AntitoneOn (fun s => V (z s)) (Icc 0 t) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (fun s hs => (hcomp (hsol s hs).2 (hpos s hs)).continuousAt.continuousWithinAt)
          (fun s hs => (hcomp (hsol s (interior_subset hs)).2
            (hpos s (interior_subset hs))).hasDerivWithinAt) fun s hs =>
          neg_nonpos.2 (Finset.sum_nonneg fun i _ => div_nonneg
            (mul_nonneg (hc i).le (sq_nonneg _)) (hpos s (interior_subset hs) i).le)
      have h := hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
      have htt := hpos t (right_mem_Icc.2 ht)
      exact ⟨fun i => (htt i).le, fun i _ => htt i, by simpa only [h0] using h⟩
  refine ⟨fun t => (z t).1, fun t => (z t).2, congrArg Prod.fst hz0, congrArg Prod.snd hz0,
    fun t ht => ?_⟩
  have hzc : ∀ s ∈ Icc 0 t, z s ∈ D ∧ HasDerivAt z (F (z s)) s := fun s hs =>
    ⟨(hz s hs.1).1.2.1, (hz s hs.1).2⟩
  obtain ⟨hzK, hzd⟩ := hz t ht
  exact ⟨hposz z t hz0 hzc t (right_mem_Icc.2 ht), hzd.fst,
    fun i => hasDerivAt_pi.1 hzd.snd i, hzK.2.2⟩

/-- A function which is differentiable on `[0, ∞)` with bounded derivative is uniformly
continuous there. -/
private lemma uniformContinuousOn_Ici_of_bounded_deriv {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (f' t) t) (hC : ∀ t ∈ Ici (0 : ℝ), |f' t| ≤ C) :
    UniformContinuousOn f (Ici 0) := by
  refine (Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := C.toNNReal) (convex_Ici 0)
    (fun t ht => (hf t ht).hasDerivWithinAt) fun t ht => ?_).uniformContinuousOn
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C ((abs_nonneg _).trans (hC t ht))]
  exact hC t ht

/-- **The rates of the circuit converge.** Along a solution with positive rates, confined to compact
intervals, and a bounded primal state, every `u i` tends to `u⋆ i`. -/
private lemma tendsto_rates {a : ι → E} {b gs : E} {r w us τ R : ι → ℝ} {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ : ∀ i, 0 < τ i) (hc : ∀ i, 0 < r i + ⟪a i, gs⟫) (hus : ∀ i, 0 ≤ us i)
    (heq : ∀ i, us i * (r i + ⟪a i, gs⟫) = w i) (hbal : ∑ i, us i • a i = b)
    {g : ℝ → E} {u : ℝ → ι → ℝ} (hpos : ∀ t, 0 ≤ t → ∀ j, 0 < u t j)
    (hR : ∀ t, 0 ≤ t → ∀ j, u t j ≤ R j)
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (τ₀⁻¹ • (∑ i, u t i • a i - b)) t)
    (hu : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => u s i)
      ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))) t) (i : ι)
    {C : ℝ} (hC : ∀ t, 0 ≤ t → |(τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))| ≤ C) :
    Tendsto (fun t => u t i) atTop (𝓝 (us i)) := by
  set d : ℝ → ℝ := fun t => ∑ j, (r j + ⟪a j, gs⟫) * (u t j - us j) ^ 2 / u t j with hd
  have hdnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ d t := fun t ht => Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (hc j).le (sq_nonneg _)) (hpos t ht j).le
  have hint : IntegrableOn d (Ioi 0) := by
    refine integrableOn_Ioi_of_hasDerivAt_neg (m := 0) (fun t ht => hasDerivAt_lyapunov hτ₀.ne'
      (fun j => (hτ j).ne') heq hbal (hpos t ht) (hg t ht) (hu t ht)) hdnn fun t ht => ?_
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (hτ j).le ?_)
    rcases (hus j).eq_or_lt with h0 | h0
    · simpa [← h0] using (hpos t ht j).le
    have h := mul_log_sub_mul_le (hus j) one_pos (hpos t ht j)
    rw [div_one] at h
    linarith
  set f : ℝ → ℝ := fun t => (u t i - us i) ^ 2 with hf
  have hfd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f
      (2 * (u t i - us i) * ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫)))) t := fun t ht => by
    simpa [hf] using ((hu t ht i).sub_const (us i)).fun_pow 2
  have hfuc : UniformContinuousOn f (Ici 0) := by
    refine uniformContinuousOn_Ici_of_bounded_deriv (C := 2 * (R i + us i) * C) hfd fun t ht => ?_
    have h1 : |u t i - us i| ≤ R i + us i :=
      abs_le.2 ⟨by linarith [hR t ht i, hpos t ht i, hus i], by linarith [hR t ht i, hus i]⟩
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) (hC t ht) (abs_nonneg _)
      (mul_nonneg zero_le_two ((abs_nonneg _).trans h1))
  have hfint : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono' (hint.const_mul (R i / (r i + ⟪a i, gs⟫)))
      ((hfuc.continuousOn.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_)
    have h1 : (r i + ⟪a i, gs⟫) * f t / u t i ≤ d t :=
      Finset.single_le_sum (f := fun j => (r j + ⟪a j, gs⟫) * (u t j - us j) ^ 2 / u t j)
        (fun j _ => div_nonneg (mul_nonneg (hc j).le (sq_nonneg _)) (hpos t ht.le j).le)
        (Finset.mem_univ i)
    rw [Real.norm_of_nonneg (sq_nonneg _), div_mul_eq_mul_div, le_div_iff₀ (hc i)]
    rw [div_le_iff₀ (hpos t ht.le i)] at h1
    refine (mul_comm _ _).trans_le (h1.trans ?_)
    rw [mul_comm (R i)]
    exact mul_le_mul_of_nonneg_left (hR t ht.le i) (hdnn t ht.le)
  have h0 := tendsto_zero_of_uniformContinuousOn_of_integrableOn_Ioi hfuc hfint
  have h1 := h0.sqrt
  simp only [hf, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h1
  exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 h1)

/-- **Convergence of the affine forms.** If moreover the velocities of the primal state and of the
rates are bounded, every `⟪a i, g⟫` tends to its equilibrium value. -/
private lemma tendsto_affine {a : ι → E} {b gs : E} {r w us τ R : ι → ℝ} {τ₀ : ℝ}
    (heq : ∀ i, us i * (r i + ⟪a i, gs⟫) = w i)
    {g : ℝ → E} {u : ℝ → ι → ℝ}
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (τ₀⁻¹ • (∑ i, u t i • a i - b)) t)
    (hu : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => u s i)
      ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))) t) (i : ι) (hτ : τ i ≠ 0)
    (hus : 0 < us i) {C Q G : ℝ} (hR : ∀ t, 0 ≤ t → |u t i| ≤ R i)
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
  have hdiv := hprod.div hlim hus.ne'
  have e : w i / us i = r i + ⟪a i, gs⟫ := by
    rw [← heq i, mul_div_cancel_left₀ _ hus.ne']
  rw [e] at hdiv
  have h : Tendsto (fun t => r i + ⟪a i, g t⟫) atTop (𝓝 (r i + ⟪a i, gs⟫)) := by
    refine hdiv.congr' ?_
    filter_upwards [hlim.eventually (eventually_gt_nhds hus)] with t ht
    rw [Pi.div_apply, mul_div_cancel_left₀ _ ht.ne']
  simpa using h.sub_const (r i)

omit [InnerProductSpace ℝ E] in
/-- The Lyapunov function of the circuit vanishes only at the equilibrium: on nonnegative rates
which are positive where the equilibrium rate is, it is positive elsewhere. -/
private lemma lyapunov_pos_of_ne {gs : E} {us τ : ι → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hτ : ∀ i, 0 < τ i) (hus : ∀ i, 0 ≤ us i) {p : E × (ι → ℝ)} (h0 : ∀ i, 0 ≤ p.2 i)
    (hpos : ∀ i, us i ≠ 0 → 0 < p.2 i) (hne : p ≠ (gs, us)) :
    0 < τ₀ / 2 * ‖p.1 - gs‖ ^ 2
      + ∑ i, τ i * (p.2 i - us i - us i * (log (p.2 i) - log (us i))) := by
  have hterm : ∀ i, 0 ≤ p.2 i - us i - us i * (log (p.2 i) - log (us i)) ∧
      (p.2 i ≠ us i → 0 < p.2 i - us i - us i * (log (p.2 i) - log (us i))) := fun i => by
    rcases (hus i).eq_or_lt with hi | hi
    · rw [← hi]
      simp only [sub_zero, zero_mul]
      exact ⟨h0 i, fun h => (h0 i).lt_of_ne' h⟩
    have hp := hpos i hi.ne'
    have hq : us i * (p.2 i / us i - 1) = p.2 i - us i := by
      rw [mul_sub, mul_div_cancel₀ _ hi.ne', mul_one]
    have hlog : log (p.2 i) - log (us i) = log (p.2 i / us i) := (log_div hp.ne' hi.ne').symm
    rw [hlog]
    refine ⟨?_, fun h => ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hi)) hi.le]
    · nlinarith [mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hp hi)
        fun h1 => h ((div_eq_one_iff_eq hi.ne').1 h1)) hi]
  have hsum : 0 ≤ ∑ i, τ i * (p.2 i - us i - us i * (log (p.2 i) - log (us i))) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hτ i).le (hterm i).1
  rcases eq_or_ne p.1 gs with h1 | h1
  swap
  · exact add_pos_of_pos_of_nonneg (mul_pos (half_pos hτ₀)
      (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 h1)) 2)) hsum
  obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h2 : p.2 = us => hne (Prod.ext h1 h2)
  refine add_pos_of_nonneg_of_pos (by positivity) (Finset.sum_pos'
    (fun j _ => mul_nonneg (hτ j).le (hterm j).1) ⟨i, Finset.mem_univ i, ?_⟩)
  exact mul_pos (hτ i) ((hterm i).2 hi)

/-- **Lyapunov stability of the circuit.** From every state with positive rates close enough to the
equilibrium there is a solution on `[0, ∞)`, with positive rates, which stays close to it. -/
theorem exists_solution_stable [FiniteDimensional ℝ E] {a : ι → E} {b gs : E}
    {r w us τ : ι → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ : ∀ i, 0 < τ i)
    (hc : ∀ i, 0 < r i + ⟪a i, gs⟫) (hus : ∀ i, 0 ≤ us i)
    (heq : ∀ i, us i * (r i + ⟪a i, gs⟫) = w i) (hbal : ∑ i, us i • a i = b) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g₀ : E) (u₀ : ι → ℝ), (∀ i, 0 < u₀ i) → dist (g₀, u₀) (gs, us) < δ →
      ∃ (g : ℝ → E) (u : ℝ → ι → ℝ), g 0 = g₀ ∧ u 0 = u₀ ∧ ∀ t, 0 ≤ t → (∀ i, 0 < u t i) ∧
        HasDerivAt g (τ₀⁻¹ • (∑ i, u t i • a i - b)) t ∧
        (∀ i, HasDerivAt (fun s => u s i)
          ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))) t) ∧
        dist (g t, u t) (gs, us) < ε := by
  set V : E × (ι → ℝ) → ℝ := fun p => τ₀ / 2 * ‖p.1 - gs‖ ^ 2
    + ∑ i, τ i * (p.2 i - us i - us i * (log (p.2 i) - log (us i))) with hV
  set D : Set (E × (ι → ℝ)) := {p | ∀ i, us i ≠ 0 → 0 < p.2 i} with hD
  have hVc : ContinuousOn V D := by
    refine (by fun_prop : Continuous fun p : E × (ι → ℝ) =>
      τ₀ / 2 * ‖p.1 - gs‖ ^ 2).continuousOn.add
      (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_)
    have hc2 : ContinuousOn (fun p : E × (ι → ℝ) => p.2 i) D := by fun_prop
    refine (hc2.sub continuousOn_const).sub ?_
    rcases eq_or_ne (us i) 0 with h | h
    · simp only [h, zero_mul]
      exact continuousOn_const
    exact continuousOn_const.mul ((hc2.log fun p hp => (hp i h).ne').sub continuousOn_const)
  set K := {p : E × (ι → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ (∀ i, us i ≠ 0 → 0 < p.2 i) ∧ V p ≤ 1} with hK
  have hKc : IsCompact (K \ Metric.ball (gs, us) ε) :=
    (isCompact_sublevel hτ₀ hτ hus 1).diff Metric.isOpen_ball
  obtain ⟨m, hm0, hm⟩ := hKc.exists_forall_le' (a := 0) (hVc.mono fun p hp => hp.1.2.1)
    fun p hp => lyapunov_pos_of_ne hτ₀ hτ hus hp.1.1 hp.1.2.1 fun h =>
      hp.2 (h ▸ Metric.mem_ball_self hε)
  have hV0 : V (gs, us) = 0 := by simp [hV]
  have hVat : ContinuousAt V (gs, us) := hVc.continuousAt
    ((isOpen_setOf_pos_of_ne us).mem_nhds fun i hi => (hus i).lt_of_ne' hi)
  obtain ⟨δ, hδ, hVδ⟩ := Metric.eventually_nhds_iff.1
    (hVat.eventually (gt_mem_nhds (by rw [hV0]; exact lt_min hm0 one_pos)))
  refine ⟨δ, hδ, fun g₀ u₀ hu₀ hd => ?_⟩
  obtain ⟨g, u, hg0, hu0, h⟩ := exists_solution hτ₀ hτ hc hus heq hbal g₀ hu₀
  refine ⟨g, u, hg0, hu0, fun t ht => ⟨(h t ht).1, (h t ht).2.1, (h t ht).2.2.1, ?_⟩⟩
  have hlt : V (g t, u t) < min m 1 := (h t ht).2.2.2.trans_lt (hVδ hd)
  by_contra hfar
  exact (lt_min_iff.1 hlt).1.not_ge (hm _ ⟨⟨fun i => ((h t ht).1 i).le,
    fun i _ => (h t ht).1 i, (lt_min_iff.1 hlt).2.le⟩, hfar⟩)

/-- **Global stability of the circuit.** If it has an equilibrium with nonnegative rates at which
the
affine forms are positive, then from every state with positive rates it has a solution on `[0, ∞)`
with positive rates, along which every rate tends to its equilibrium value, and `⟪a i, g⟫` to
`⟪a i, g⋆⟫` whenever the equilibrium rate is positive. The time constants are arbitrary. -/
theorem exists_solution_tendsto [FiniteDimensional ℝ E] {a : ι → E} {b gs : E}
    {r w us τ : ι → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ : ∀ i, 0 < τ i)
    (hc : ∀ i, 0 < r i + ⟪a i, gs⟫) (hus : ∀ i, 0 ≤ us i)
    (heq : ∀ i, us i * (r i + ⟪a i, gs⟫) = w i)
    (hbal : ∑ i, us i • a i = b) (g₀ : E) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ∃ (g : ℝ → E) (u : ℝ → ι → ℝ), g 0 = g₀ ∧ u 0 = u₀ ∧
      (∀ t, 0 ≤ t → (∀ i, 0 < u t i) ∧
        HasDerivAt g (τ₀⁻¹ • (∑ i, u t i • a i - b)) t ∧
        ∀ i, HasDerivAt (fun s => u s i)
          ((τ i)⁻¹ * (w i - u t i * (r i + ⟪a i, g t⟫))) t) ∧
      (∀ i, Tendsto (fun t => u t i) atTop (𝓝 (us i))) ∧
      ∀ i, 0 < us i → Tendsto (fun t => ⟪a i, g t⟫) atTop (𝓝 ⟪a i, gs⟫) := by
  obtain ⟨g, u, hg0, hu0, h⟩ := exists_solution hτ₀ hτ hc hus heq hbal g₀ hu₀
  obtain ⟨ρ, δ, R, hδ, hb⟩ := exists_bounds_of_lyapunov_le (E := E) hτ₀ hτ hus
    (τ₀ / 2 * ‖g₀ - gs‖ ^ 2 + ∑ i, τ i * (u₀ i - us i - us i * (log (u₀ i) - log (us i))))
  have hbox : ∀ t, 0 ≤ t → ‖g t - gs‖ ≤ ρ ∧ ∀ i, u t i ∈ Icc (δ i) (R i) := fun t ht =>
    hb _ _ (fun i => ((h t ht).1 i).le) (fun i _ => (h t ht).1 i) (h t ht).2.2.2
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
    tendsto_rates hτ₀ hτ hc hus heq hbal (fun t ht => (h t ht).1)
      (fun t ht j => ((hbox t ht).2 j).2)
      (fun t ht => (h t ht).2.1) hsol i (hC i)
  refine ⟨g, u, hg0, hu0, fun t ht => ⟨(h t ht).1, (h t ht).2.1, hsol t ht⟩, hlim, fun i hi => ?_⟩
  refine tendsto_affine heq (fun t ht => (h t ht).2.1) hsol i (hτ i).ne' hi
    (G := ‖a i‖ * G) (fun t ht => habs t ht i) (hC i) (hQ i) (fun t ht => ?_) (hlim i)
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hvel t ht) (norm_nonneg _))

end PrimalDualCircuit

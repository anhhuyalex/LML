/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSharpnessLattice
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticality
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniquenessField
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingGraphInequalities
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivLimitSupremum
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import Mathlib.Probability.Moments.Tilted
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Probability.LatticeFieldTheory.Ising.Basic
import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Probability.Gibbs.Ising.CriticalBeta
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingOnsager
import Mathlib.Analysis.Convex.Deriv

/-!
# An upper bound for the critical inverse temperature of the square lattice

The critical inverse temperature of the Ising model on `ℤ²` is at most `½ log (1 + √2)`, the point
where Onsager's free energy is singular. Below the critical point the susceptibility is bounded,
so by Lebowitz' inequality the second derivatives of the finite-volume pressures are bounded
uniformly in the volume. The limit therefore cannot have a second derivative that tends to `+∞`.

## Main results

* `TauCeti.isingCriticalBeta_two_le`: `β_c(2) ≤ log (1 + √2) / 2`.

## References

* L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder
  transition*, Phys. Rev. 65 (1944), 117–149.
* M. Aizenman, D. J. Barsky, R. Fernández, *The phase transition in a general class of Ising-type
  models is sharp*, J. Stat. Phys. 47 (1987), 343–374, for the sharpness that is used here.
-/

public section

open Finset Real Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti

open TauCeti.LatticeFieldTheory

/-- The square `{0, …, n - 1}²`. -/
local notation "C[" n "]" => Fintype.piFinset fun _ : Fin 2 ↦ Ico (0 : ℤ) (n : ℕ)

/-- The nearest-neighbour graph on the square. -/
local notation "G[" n "]" =>
  SimpleGraph.induce (SetLike.coe (C[n]) : Set (Fin 2 → ℤ)) (latticeGraph 2)

/-- The sum over the bonds of the square of the products of the spins at their ends. -/
local notation "X[" n "]" => fun x : (SetLike.coe (C[n]) : Set (Fin 2 → ℤ)) → ℤˣ ↦
  ∑ e ∈ SimpleGraph.edgeFinset (G[n]), Sym2.mul (Sym2.map (fun v ↦ (x v : ℝ)) e)

/-- Onsager's free energy for equal couplings. -/
local notation "F[" β "]" => (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
  log (cosh (2 * β) * cosh (2 * β) - sinh (2 * β) * cos θ - sinh (2 * β) * cos φ)) /
    (8 * π ^ 2)

/-- Without field the energy is `β` times the sum over the bonds. -/
private lemma isingEnergy_square (n : ℕ) (β : ℝ) :
    SimpleGraph.isingEnergy (G[n]) 0 (fun _ ↦ β) = fun x ↦ β * (X[n]) x := by
  funext x
  refine ((G[n]).isingEnergy_const 0 β x).trans ?_
  simp [SimpleGraph.isingEnergy_apply]

/-- The finite-volume pressures converge to Onsager's free energy, up to `log 2`. -/
private lemma tendsto_cgf_square (β : ℝ) :
    Tendsto (fun n : ℕ ↦ cgf (X[n + 1]) Measure.count β / ((n + 1 : ℕ) : ℝ) ^ 2 - log 2) atTop
      (𝓝 (F[β])) := by
  have hdiag : Tendsto (fun n : ℕ ↦ fun _ : Fin 2 ↦ n + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨univ.sup b, fun n hn i ↦
      (le_sup (mem_univ i)).trans (hn.trans n.le_succ)⟩
  refine ((Ising.tendsto_log_partitionFunction_square_div fun _ ↦ β).comp hdiag).congr fun n ↦ ?_
  have hcard : #(C[n + 1]) = (n + 1) ^ 2 := by simp
  have hZ : (partitionFunction (nearestNeighbourCoupling (fun _ ↦ β) ∘ Sym2.map
        ((↑) : C[n + 1] → Fin 2 → ℤ)) TauCeti.Probability.rademacherMeasure).toReal =
      (2 ^ (n + 1) ^ 2)⁻¹ * ∫ x, exp (β * (X[n + 1]) x) ∂Measure.count := by
    rw [toReal_partitionFunction_rademacherMeasure, Fintype.card_coe, hcard]
    congr 1
    have h := sum_exp_nearestNeighbour_eq (C[n + 1]) β 0
    simp only [zero_mul, add_zero] at h
    simp only [hamiltonian_def, neg_neg]
    refine h.trans (integral_congr_ae (.of_forall fun x ↦ congrArg exp ?_))
    exact congrFun (isingEnergy_square (n + 1) β) x
  have hpos : 0 < ∫ x, exp (β * (X[n + 1]) x) ∂Measure.count := by
    rw [integral_count]
    exact sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  rw [Function.comp_apply, hZ, log_mul (by positivity) hpos.ne', log_inv, log_pow, prod_const,
    card_univ, Fintype.card_fin, cgf, mgf]
  push_cast at hn ⊢
  field_simp
  ring

/-- Below the critical point the second derivatives of the finite-volume pressures are bounded
uniformly in the volume. -/
private lemma exists_deriv_deriv_cgf_square_le {β₂ : ℝ} (hβ₂ : 0 ≤ β₂)
    (hc : ENNReal.ofReal β₂ < isingCriticalBeta 2) :
    ∃ K : ℝ, ∀ n : ℕ, ∀ β ∈ Set.Icc 0 β₂,
      iteratedDeriv 2 (cgf (X[n]) Measure.count) β / (n : ℝ) ^ 2 ≤ K := by
  obtain ⟨χ, hχ⟩ := exists_sum_integral_spin_mul_spin_le_of_lt_criticalBeta hβ₂ hc
  refine ⟨16 * max χ 0, fun n β hβ ↦ ?_⟩
  have hdeg (v : (SetLike.coe (C[n]) : Set (Fin 2 → ℤ))) : (G[n]).degree v ≤ 4 := by
    refine le_of_le_of_eq ?_ (latticeGraph_degree (d := 2) v.val)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_) Subtype.val_injective.injOn
    simpa using hw
  have hmono (u z : (SetLike.coe (C[n]) : Set (Fin 2 → ℤ))) :
      ∫ x, (((x u : ℤˣ) : ℤ) : ℝ) * (((x z : ℤˣ) : ℤ) : ℝ)
          ∂Measure.count.tilted ((G[n]).isingEnergy 0 fun _ ↦ β) ≤
        ∫ x, (((x u : ℤˣ) : ℤ) : ℝ) * (((x z : ℤˣ) : ℤ) : ℝ)
          ∂Measure.count.tilted ((G[n]).isingEnergy 0 fun _ ↦ β₂) := by
    have h := (G[n]).abs_integral_tilted_isingEnergy_le le_rfl (h := 0) (h' := 0)
      (J := fun _ ↦ β₂) (J' := fun _ ↦ β) (fun _ ↦ by simp) (fun _ _ ↦ hβ₂)
      (fun _ _ ↦ (abs_of_nonneg hβ.1).trans_le hβ.2)
      (Pi.evalMonoidHom (fun _ ↦ ℤˣ) u * Pi.evalMonoidHom (fun _ ↦ ℤˣ) z)
    simp only [mul_apply, Pi.evalMonoidHom_apply, Units.val_mul, Int.cast_mul] at h
    exact (le_abs_self _).trans h
  have hvar := (G[n]).variance_sum_edges_isingEnergy_le (χ := max χ 0) hβ.1 hdeg fun u ↦
    ((sum_le_sum fun z _ ↦ hmono u z).trans (hχ _ u)).trans (le_max_left _ _)
  rw [isingEnergy_square] at hvar
  have hint : β ∈ interior (integrableExpSet (X[n]) Measure.count) := by
    have h : integrableExpSet (X[n]) Measure.count = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ Integrable.of_finite
    rw [h, interior_univ]
    trivial
  rw [variance_tilted_mul hint] at hvar
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (hvar.trans_eq ?_)
  simp only [coe_sort_coe, Fintype.card_coe, Fintype.card_piFinset, Int.card_Ico, sub_zero,
    Int.toNat_natCast, prod_const, card_univ, Fintype.card_fin]
  push_cast
  ring

/-- A bound on the second derivative makes a finite-volume pressure minus a parabola concave. -/
private lemma concaveOn_cgf_square (n : ℕ) {β₂ K : ℝ}
    (hK : ∀ n : ℕ, ∀ β ∈ Set.Icc 0 β₂,
      iteratedDeriv 2 (cgf (X[n]) Measure.count) β / (n : ℝ) ^ 2 ≤ K) :
    ConcaveOn ℝ (Set.Ioo 0 β₂) fun β ↦
      cgf (X[n + 1]) Measure.count β / ((n + 1 : ℕ) : ℝ) ^ 2 - log 2 - K / 2 * β ^ 2 := by
  have han (n : ℕ) : AnalyticOnNhd ℝ (cgf (X[n]) Measure.count) Set.univ := fun t _ ↦ by
    refine analyticAt_cgf ?_
    have h : integrableExpSet (X[n]) Measure.count = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ Integrable.of_finite
    rw [h, interior_univ]
    trivial
  have hd (t : ℝ) : HasDerivAt
      (fun β ↦ cgf (X[n + 1]) Measure.count β / ((n + 1 : ℕ) : ℝ) ^ 2 - log 2 - K / 2 * β ^ 2)
      (deriv (cgf (X[n + 1]) Measure.count) t / ((n + 1 : ℕ) : ℝ) ^ 2 - K * t) t := by
    refine (((han (n + 1) t trivial).differentiableAt.hasDerivAt.div_const _).sub_const
      _).sub (((hasDerivAt_pow 2 t).const_mul (K / 2)).congr_deriv ?_)
    push_cast
    ring
  have hd2 (t : ℝ) : HasDerivAt
      (fun t ↦ deriv (cgf (X[n + 1]) Measure.count) t / ((n + 1 : ℕ) : ℝ) ^ 2 - K * t)
      (iteratedDeriv 2 (cgf (X[n + 1]) Measure.count) t / ((n + 1 : ℕ) : ℝ) ^ 2 - K) t := by
    have h2 := ((han (n + 1)).deriv t trivial).differentiableAt.hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((h2.div_const _).sub ((hasDerivAt_id t).const_mul K)).congr_deriv (by rw [mul_one])
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioo _ _)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ (hd2 t).hasDerivWithinAt) fun t ht ↦ ?_
  rw [interior_Ioo] at ht
  exact sub_nonpos.2 (hK _ _ ⟨ht.1.le, ht.2.le⟩)

/-- **The critical inverse temperature of the square lattice** is at most `½ log (1 + √2)`. -/
theorem isingCriticalBeta_two_le :
    isingCriticalBeta 2 ≤ ENNReal.ofReal (log (1 + √2) / 2) := by
  set β₀ := log (1 + √2) / 2 with hβ₀
  have hβ₀0 : 0 < β₀ := div_pos (log_pos (by linarith [sqrt_pos.2 (two_pos (α := ℝ))])) two_pos
  have hsinh : sinh (2 * β₀) = 1 := by
    rw [show 2 * β₀ = arsinh 1 by
      rw [hβ₀, arsinh, one_pow, one_add_one_eq_two]; ring, sinh_arsinh]
  by_contra h
  obtain ⟨β₂, hβ₂, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 h)
  have hlt : β₀ < β₂ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hβ₀0.le).1 h1
  obtain ⟨K, hK⟩ := exists_deriv_deriv_cgf_square_le hβ₂ h2
  set f : ℕ → ℝ → ℝ := fun n β ↦
    cgf (X[n + 1]) Measure.count β / ((n + 1 : ℕ) : ℝ) ^ 2 - log 2 with hf
  have hlim : ConcaveOn ℝ (Set.Ioo 0 β₂) fun β ↦ F[β] - K / 2 * β ^ 2 := by
    have ht (t : ℝ) : Tendsto (fun n ↦ f n t - K / 2 * t ^ 2) atTop (𝓝 (F[t] - K / 2 * t ^ 2)) :=
      (tendsto_cgf_square t).sub_const _
    exact neg_convexOn_iff.1 <| TauCeti.convexOn_of_tendsto
      (.of_forall fun n ↦ (concaveOn_cgf_square n hK).neg) fun t _ ↦ (ht t).neg
  have htop : Tendsto (deriv (deriv fun β ↦ F[β])) (𝓝[≠] β₀) atTop := by
    have h := Ising.tendsto_deriv_deriv_onsager_integral_atTop (K := fun _ ↦ 1) (β₀ := β₀)
      (fun _ ↦ one_pos) hβ₀0 (by rw [mul_one, hsinh, one_mul])
    simpa only [mul_one] using h
  have hev : ∀ᶠ β in 𝓝[≠] β₀, max K 0 < deriv (deriv fun β ↦ F[β]) β ∧ β ∈ Set.Ioo 0 β₂ :=
    (htop.eventually_gt_atTop _).and
      (nhdsWithin_le_nhds (Ioo_mem_nhds hβ₀0 hlt))
  obtain ⟨x, hx⟩ := (eventually_eventually_nhdsWithin.2 hev |>.and self_mem_nhdsWithin).exists
  rw [isOpen_compl_singleton.nhdsWithin_eq hx.2] at hx
  have hxx := hx.1.self_of_nhds
  refine (deriv_deriv_le_of_concaveOn_sub (C := K) hlim (by rw [interior_Ioo]; exact hxx.2)
    (hx.1.mono fun y hy ↦ ?_)).not_gt ((le_max_left _ _).trans_lt hxx.1)
  exact differentiableAt_of_deriv_ne_zero ((le_max_right _ _).trans_lt hy.1).ne'

end TauCeti

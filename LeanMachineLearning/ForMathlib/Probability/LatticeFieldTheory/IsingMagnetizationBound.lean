/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingGraphInequalities
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSharpnessInequality
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingVolume
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The magnetization lower bound of Duminil-Copin and Tassion

On a countable graph of bounded degree, let the field be `h > 0` and let every finite set `S`
around `o` have boundary flux `φ_β(S) ≥ 1` for `β ∈ [β₁, β₂]`. If the magnetizations in all finite
volumes at `β₂` are at most `m`, and `m` is the least such bound at `o`, then
`(1 - m²) log (β₂ / β₁) ≤ m²`. The bound does not depend on `h`, so the magnetization stays away
from zero as the field vanishes.

## Main results

* `SimpleGraph.one_sub_sq_mul_log_le_sq`: the lower bound.

## References

* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745, Section 2.3. There the
  bound is `M² ≥ (β² - β̃²) / β²` on `ℤ^d`, from a differential inequality.
-/

public section

open Finset MeasureTheory Filter Real
open scoped Topology

namespace SimpleGraph

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- The magnetization at `u` in the volume `Λ`, with coupling `β` and field `h`. -/
local notation "M⟪" u "⟫[" Λ ", " β ", " h "]" =>
  ∫ x, (((x u : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
    (SimpleGraph.isingEnergy (SimpleGraph.induce (SetLike.coe (Λ : Finset α)) G) (fun _ ↦ h)
      fun _ ↦ β)

omit [DecidableEq α] in
/-- A magnetization in a ferromagnet in a nonnegative field lies between `0` and `1`, increases
with the coupling and the field, and increases with the volume. -/
private lemma magnetization_bounds {S Λ : Finset α} (hS : S ⊆ Λ) {β β' h : ℝ} (hβ : 0 ≤ β)
    (hβ' : β ≤ β') (hh : 0 ≤ h) (u : (SetLike.coe S : Set α)) :
    0 ≤ M⟪u⟫[S, β, h] ∧ M⟪u⟫[S, β, h] ≤ 1 ∧ M⟪u⟫[S, β, h] ≤ M⟪u⟫[S, β', h] ∧
      M⟪u⟫[S, β, h] ≤ M⟪⟨u.val, hS u.property⟩⟫[Λ, β, h] := by
  classical
  set ψ : (Set.Elem (SetLike.coe S : Set α) → ℤˣ) →* ℤˣ := Pi.evalMonoidHom (fun _ ↦ ℤˣ) u
  set H := G.induce (SetLike.coe S : Set α) with hH
  have h0 := H.abs_integral_tilted_isingEnergy_le le_rfl (h := fun _ ↦ h) (h' := fun _ ↦ h)
    (J := fun _ ↦ β) (J' := fun _ ↦ β) (fun _ ↦ (abs_of_nonneg hh).le) (fun _ _ ↦ hβ)
    (fun _ _ ↦ (abs_of_nonneg hβ).le) ψ
  have h1 := H.abs_integral_tilted_isingEnergy_le le_rfl (h := fun _ ↦ h) (h' := fun _ ↦ h)
    (J := fun _ ↦ β') (J' := fun _ ↦ β) (fun _ ↦ (abs_of_nonneg hh).le) (fun _ _ ↦ hβ.trans hβ')
    (fun _ _ ↦ (abs_of_nonneg hβ).trans_le hβ') ψ
  have h2 := G.integral_tilted_isingEnergy_induce_mono hS (h := fun _ ↦ h) (J := fun _ ↦ β)
    (fun _ ↦ hh) (fun _ _ ↦ hβ) ψ
  have : IsProbabilityMeasure (Measure.count.tilted
      (H.isingEnergy (fun _ ↦ h) fun _ ↦ β)) := isProbabilityMeasure_tilted .of_finite
  refine ⟨(abs_nonneg _).trans h0, ?_, (le_abs_self _).trans h1, h2⟩
  refine (integral_mono .of_finite (integrable_const 1) fun x ↦ ?_).trans_eq (by simp)
  rcases Int.units_eq_one_or (x u) with hx | hx <;> simp [hx]

omit [DecidableEq α] in
/-- In a finite volume a magnetization is a smooth function of the coupling. -/
private lemma contDiff_magnetization (Λ : Finset α) (h : ℝ) (u : (SetLike.coe Λ : Set α)) :
    ContDiff ℝ 1 fun β : ℝ ↦ M⟪u⟫[Λ, β, h] := by
  classical
  set H := G.induce (SetLike.coe Λ : Set α)
  have hE (x : Set.Elem (SetLike.coe Λ : Set α) → ℤˣ) :
      ContDiff ℝ 1 fun β : ℝ ↦ exp (H.isingEnergy (fun _ ↦ h) (fun _ ↦ β) x) := by
    simp only [isingEnergy_apply]
    exact (contDiff_const.add <| ContDiff.sum fun e _ ↦ contDiff_id.mul contDiff_const).exp
  simp only [integral_tilted, integral_count, smul_eq_mul]
  refine ContDiff.sum fun x _ ↦ ((hE x).div ?_ fun _ ↦ ?_).mul contDiff_const
  · exact ContDiff.sum fun y _ ↦ hE y
  · exact (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty).ne'

/-- The boundary term of the differential inequality is at most the difference of the
magnetizations in `Λ` and in its interior. -/
private lemma boundary_term_le [G.LocallyFinite] {Δ : ℕ} (hΔ : ∀ x, #(G.neighborFinset x) ≤ Δ)
    (Λ Λ' : Finset α) (hsub : Λ' ⊆ Λ) (hint : ∀ x ∈ Λ', G.neighborFinset x ⊆ Λ) {β h : ℝ}
    (hβ : 0 ≤ β) (hh : 0 < h) {o : α} (ho : o ∈ Λ') :
    let μ := Measure.count.tilted
      ((G.induce (SetLike.coe Λ : Set α)).isingEnergy (fun _ ↦ h) fun _ ↦ β)
    let o' : (SetLike.coe Λ : Set α) := ⟨o, hsub ho⟩
    ∑ x : (SetLike.coe Λ : Set α), (#(G.neighborFinset x \ Λ) : ℝ) *
        ((∫ y, (((y x : ℤˣ) : ℤ) : ℝ) * (((y o' : ℤˣ) : ℤ) : ℝ) ∂μ) -
          (∫ y, (((y x : ℤˣ) : ℤ) : ℝ) ∂μ) * M⟪o'⟫[Λ, β, h]) ≤
      Δ / h * (M⟪o'⟫[Λ, β, h] - M⟪⟨o, ho⟩⟫[Λ', β, h]) := by
  classical
  intro μ o'
  set H := G.induce (SetLike.coe Λ : Set α) with hH
  set b : Set.Elem (SetLike.coe Λ : Set α) → ℕ := fun x ↦ #(G.neighborFinset x \ Λ) with hb
  have hbΔ (x) : b x ≤ Δ := (card_le_card sdiff_subset).trans (hΔ _)
  set h' : Set.Elem (SetLike.coe Λ : Set α) → ℝ := fun x ↦ h * b x / Δ with hh'
  have h'0 (x) : 0 ≤ h' x := by positivity
  have h'le (x) : h' x ≤ h := by
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hh.le ?_
    exact mul_le_mul_of_nonneg_left (mod_cast hbΔ x) hh.le
  have hscale (x) : (b x : ℝ) = Δ / h * h' x := by
    rcases eq_or_ne Δ 0 with hz | hz
    · simp [hz, Nat.le_zero.1 (hz ▸ hbΔ x)]
    · have : (Δ : ℝ) ≠ 0 := mod_cast hz
      simp only [hh']
      field_simp
  have key := H.sum_mul_truncated_le_isingEnergy (h := fun _ ↦ h) (h' := h') (J := fun _ ↦ β) h'0
    h'le (fun _ _ ↦ hβ) o'
  have hlow : M⟪⟨o, ho⟩⟫[Λ', β, h] ≤ ∫ x, (((x o' : ℤˣ) : ℤ) : ℝ)
      ∂Measure.count.tilted (H.isingEnergy ((fun _ ↦ h) - h') fun _ ↦ β) := by
    rw [← G.integral_tilted_isingEnergy_induce_of_subset hsub (fun _ ↦ h) (fun _ ↦ β)
      fun y ↦ (((y ⟨o, ho⟩ : ℤˣ) : ℤ) : ℝ)]
    refine (le_abs_self _).trans (H.abs_integral_tilted_isingEnergy_le le_rfl
      (fun x ↦ ?_) (fun _ _ ↦ hβ) (fun e _ ↦ ?_) (Pi.evalMonoidHom (fun _ ↦ ℤˣ) o'))
    · split_ifs with hx
      · have : b x = 0 := card_eq_zero.2 (sdiff_eq_empty_iff_subset.2 (hint _ hx))
        rw [abs_of_nonneg hh.le]
        simp [hh', this]
      · rw [abs_zero]
        exact sub_nonneg.2 (h'le x)
    · split_ifs
      · exact (abs_of_nonneg hβ).le
      · rw [abs_zero]
        exact hβ
  calc _ = Δ / h * ∑ x, h' x * ((∫ y, (((y x : ℤˣ) : ℤ) : ℝ) * (((y o' : ℤˣ) : ℤ) : ℝ) ∂μ) -
          M⟪o'⟫[Λ, β, h] * ∫ y, (((y x : ℤˣ) : ℤ) : ℝ) ∂μ) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [show (#(G.neighborFinset x \ Λ) : ℝ) = b x from rfl, hscale]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans (sub_le_sub_left hlow _)) (by positivity)

/-- The differential inequality in a finite volume, with the boundary term bounded by the
difference of the magnetizations in `Λ` and in its interior. -/
private lemma le_mul_deriv_magnetization [G.LocallyFinite] {Δ : ℕ}
    (hΔ : ∀ x, #(G.neighborFinset x) ≤ Δ) (Λ Λ' : Finset α) (hsub : Λ' ⊆ Λ)
    (hint : ∀ x ∈ Λ', G.neighborFinset x ⊆ Λ) {β h m : ℝ} (hβ : 0 < β) (hh : 0 < h) {o : α}
    (ho : o ∈ Λ') (hm : ∀ u : Set.Elem (SetLike.coe Λ : Set α), M⟪u⟫[Λ, β, h] ≤ m)
    (hflux : ∀ (S : Finset α) (hS : o ∈ S), β⁻¹ ≤ ∑ x : (SetLike.coe S : Set α),
      (#(G.neighborFinset x \ S) : ℝ) * ∫ y, (((y ⟨o, hS⟩ : ℤˣ) : ℤ) : ℝ) * (((y x : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted ((G.induce (SetLike.coe S : Set α)).isingEnergy 0 fun _ ↦ β)) :
    β⁻¹ * (1 - M⟪⟨o, hsub ho⟩⟫[Λ, β, h] ^ 2) -
        Δ / h * (M⟪⟨o, hsub ho⟩⟫[Λ, β, h] - M⟪⟨o, ho⟩⟫[Λ', β, h]) ≤
      m * deriv (fun t : ℝ ↦ M⟪⟨o, hsub ho⟩⟫[Λ, t, h]) β := by
  have key := G.mul_one_sub_sq_le_mul_deriv_induce Λ (hsub ho) (h := fun _ ↦ h) (J := fun _ ↦ β)
    (J' := fun _ ↦ 1) (c := β⁻¹) (m := m) (fun _ ↦ hh.le) (fun _ _ ↦ hβ.le)
    (fun _ _ ↦ zero_le_one) hm fun S _ hS ↦ by
      simpa only [sum_const, nsmul_eq_mul, mul_one] using hflux S hS
  simp only [mul_one, sum_const, nsmul_eq_mul, add_zero] at key
  rw [deriv_comp_const_add (f := fun t : ℝ ↦ M⟪⟨o, hsub ho⟩⟫[Λ, t, h]), add_zero] at key
  have hb := boundary_term_le G hΔ Λ Λ' hsub hint hβ.le hh ho
  simp only at hb
  linarith

/-- The integrated differential inequality in a finite volume. -/
private lemma one_sub_sq_mul_log_sub_integral_le [G.LocallyFinite] {Δ : ℕ}
    (hΔ : ∀ x, #(G.neighborFinset x) ≤ Δ) (Λ Λ' : Finset α) (hsub : Λ' ⊆ Λ)
    (hint : ∀ x ∈ Λ', G.neighborFinset x ⊆ Λ) {β₁ β₂ h m : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hh : 0 < h) {o : α} (ho : o ∈ Λ')
    (hm : ∀ u : Set.Elem (SetLike.coe Λ : Set α), M⟪u⟫[Λ, β₂, h] ≤ m)
    (hflux : ∀ β ∈ Set.Icc β₁ β₂, ∀ (S : Finset α) (hS : o ∈ S),
      β⁻¹ ≤ ∑ x : (SetLike.coe S : Set α), (#(G.neighborFinset x \ S) : ℝ) *
        ∫ y, (((y ⟨o, hS⟩ : ℤˣ) : ℤ) : ℝ) * (((y x : ℤˣ) : ℤ) : ℝ)
          ∂Measure.count.tilted ((G.induce (SetLike.coe S : Set α)).isingEnergy 0 fun _ ↦ β)) :
    (1 - m ^ 2) * log (β₂ / β₁) -
        ∫ β in β₁..β₂, Δ / h * (M⟪⟨o, hsub ho⟩⟫[Λ, β, h] - M⟪⟨o, ho⟩⟫[Λ', β, h]) ≤
      m * (M⟪⟨o, hsub ho⟩⟫[Λ, β₂, h] - M⟪⟨o, hsub ho⟩⟫[Λ, β₁, h]) := by
  set F : ℝ → ℝ := fun β ↦ M⟪⟨o, hsub ho⟩⟫[Λ, β, h] with hF
  set F' : ℝ → ℝ := fun β ↦ M⟪⟨o, ho⟩⟫[Λ', β, h] with hF'
  have hFc : ContDiff ℝ 1 F := contDiff_magnetization G Λ h _
  have hF'c : ContDiff ℝ 1 F' := contDiff_magnetization G Λ' h _
  have h2 : 0 < β₂ := hβ₁.trans_le hβ
  have hm0 : 0 ≤ m := by
    have := magnetization_bounds G (Subset.refl Λ) h2.le le_rfl hh.le ⟨o, hsub ho⟩
    exact this.1.trans (hm _)
  have hinv : IntervalIntegrable (fun β : ℝ ↦ (1 - m ^ 2) * β⁻¹) volume β₁ β₂ :=
    (intervalIntegral.intervalIntegrable_inv (f := fun β : ℝ ↦ β)
      (fun x hx ↦ (hβ₁.trans_le (Set.uIcc_of_le hβ ▸ hx).1).ne') continuousOn_id).const_mul _
  have hε : IntervalIntegrable (fun β ↦ Δ / h * (F β - F' β)) volume β₁ β₂ :=
    ((hFc.continuous.sub hF'c.continuous).const_mul _).intervalIntegrable _ _
  have hd : IntervalIntegrable (deriv F) volume β₁ β₂ :=
    (hFc.continuous_deriv le_rfl).intervalIntegrable _ _
  calc (1 - m ^ 2) * log (β₂ / β₁) - ∫ β in β₁..β₂, Δ / h * (F β - F' β)
      = ∫ β in β₁..β₂, ((1 - m ^ 2) * β⁻¹ - Δ / h * (F β - F' β)) := by
        rw [intervalIntegral.integral_sub hinv hε,
          intervalIntegral.integral_const_mul _ fun β ↦ β⁻¹, integral_inv_of_pos hβ₁ h2]
    _ ≤ ∫ β in β₁..β₂, m * deriv F β := by
        refine intervalIntegral.integral_mono_on hβ (hinv.sub hε) (hd.const_mul _) fun β hb ↦ ?_
        have hβ0 : 0 < β := hβ₁.trans_le hb.1
        have hmβ (u : Set.Elem (SetLike.coe Λ : Set α)) : M⟪u⟫[Λ, β, h] ≤ m :=
          (magnetization_bounds G (Subset.refl Λ) hβ0.le hb.2 hh.le u).2.2.1.trans (hm u)
        have key := le_mul_deriv_magnetization G hΔ Λ Λ' hsub hint hβ0 hh ho hmβ (hflux β hb)
        refine le_trans (sub_le_sub_right ?_ _) key
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ ?_ (hmβ _) 2) _)
          (inv_nonneg.2 hβ0.le)
        exact (magnetization_bounds G (Subset.refl Λ) hβ0.le le_rfl hh.le ⟨o, hsub ho⟩).1
    _ = m * (F β₂ - F β₁) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
          (fun x _ ↦ (hFc.differentiable one_ne_zero).differentiableAt) hd]

/-- The magnetizations at `o` converge along growing volumes, to their least upper bound, and so
do the magnetizations in the interiors of the volumes. -/
private lemma exists_tendsto_magnetization [G.LocallyFinite] (o : α) {β h : ℝ} (hβ : 0 ≤ β)
    (hh : 0 ≤ h) : ∃ L : ℝ,
    Tendsto (fun Λ : {Λ : Finset α // insert o (G.neighborFinset o) ⊆ Λ} ↦
      M⟪⟨o, Λ.property (mem_insert_self _ _)⟩⟫[Λ.val, β, h]) atTop (𝓝 L) ∧
    Tendsto (fun Λ : {Λ : Finset α // insert o (G.neighborFinset o) ⊆ Λ} ↦
      M⟪⟨o, mem_filter.2 ⟨Λ.property (mem_insert_self _ _),
        (subset_insert _ _).trans Λ.property⟩⟩⟫[{x ∈ Λ.val | G.neighborFinset x ⊆ Λ.val}, β, h])
      atTop (𝓝 L) ∧
    (∀ (Λ : Finset α) (ho : o ∈ Λ), M⟪⟨o, ho⟩⟫[Λ, β, h] ≤ L) ∧
    ∀ b, (∀ (Λ : Finset α) (ho : o ∈ Λ), M⟪⟨o, ho⟩⟫[Λ, β, h] ≤ b) → L ≤ b := by
  let I := {Λ : Finset α // insert o (G.neighborFinset o) ⊆ Λ}
  have : Nonempty I := ⟨⟨_, Subset.rfl⟩⟩
  have : IsDirected I (· ≤ ·) := ⟨fun a b ↦
    ⟨⟨a.val ∪ b.val, a.property.trans subset_union_left⟩, subset_union_left (s₂ := b.val),
      subset_union_right (s₁ := a.val)⟩⟩
  have hoI (Λ : I) : o ∈ Λ.val := Λ.property (mem_insert_self _ _)
  set F : I → ℝ := fun Λ ↦ M⟪⟨o, hoI Λ⟩⟫[Λ.val, β, h] with hF
  have hmono {S Λ : Finset α} (hS : S ⊆ Λ) (hoS : o ∈ S) :
      M⟪⟨o, hoS⟩⟫[S, β, h] ≤ M⟪⟨o, hS hoS⟩⟫[Λ, β, h] :=
    (magnetization_bounds G hS hβ le_rfl hh ⟨o, hoS⟩).2.2.2
  have hbdd : BddAbove (Set.range F) := ⟨1, Set.forall_mem_range.2 fun Λ ↦
    (magnetization_bounds G (Subset.refl Λ.val) hβ le_rfl hh ⟨o, hoI Λ⟩).2.1⟩
  have hle (Λ : Finset α) (ho : o ∈ Λ) : M⟪⟨o, ho⟩⟫[Λ, β, h] ≤ ⨆ Λ, F Λ :=
    let Λ₁ : I := ⟨Λ ∪ insert o (G.neighborFinset o), subset_union_right⟩
    (hmono subset_union_left ho).trans (le_ciSup hbdd Λ₁)
  refine ⟨⨆ Λ, F Λ, tendsto_atTop_ciSup (fun a b hab ↦ hmono hab (hoI a)) hbdd, ?_, hle,
    fun b hb ↦ ciSup_le fun Λ ↦ hb _ _⟩
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ .of_forall fun Λ ↦ (hle _ _).trans_lt hc⟩
  obtain ⟨Λ₀, h0⟩ := exists_lt_of_lt_ciSup hc
  let Λ₁ : I := ⟨Λ₀.val ∪ Λ₀.val.biUnion fun x ↦ G.neighborFinset x,
    Λ₀.property.trans subset_union_left⟩
  filter_upwards [eventually_ge_atTop Λ₁] with Λ hΛ
  have h1 : Λ₀.val ⊆ {x ∈ Λ.val | G.neighborFinset x ⊆ Λ.val} := fun x hx ↦
    mem_filter.2 ⟨hΛ (mem_union_left _ hx),
      fun y hy ↦ hΛ (mem_union_right _ (mem_biUnion.2 ⟨x, hx, hy⟩))⟩
  exact h0.trans_le (hmono h1 (hoI Λ₀))

/-- **The magnetization lower bound.** On a countable graph of bounded degree, suppose that every
finite set around `o` has boundary flux `φ_β(S) ≥ 1` for `β ∈ [β₁, β₂]`, and that `m` is the
least upper bound of the magnetizations at `β₂` in the field `h > 0`. Then
`(1 - m²) log (β₂ / β₁) ≤ m²`. -/
theorem one_sub_sq_mul_log_le_sq [Countable α] [G.LocallyFinite] {o : α} {Δ : ℕ}
    (hΔ : ∀ x, #(G.neighborFinset x) ≤ Δ) {β₁ β₂ h m : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hh : 0 < h)
    (hm : ∀ (Λ : Finset α) (u : Set.Elem (SetLike.coe Λ : Set α)), M⟪u⟫[Λ, β₂, h] ≤ m)
    (hlub : ∀ c < m, ∃ (Λ : Finset α) (ho : o ∈ Λ), c < M⟪⟨o, ho⟩⟫[Λ, β₂, h])
    (hflux : ∀ β ∈ Set.Icc β₁ β₂, ∀ (S : Finset α) (hS : o ∈ S),
      β⁻¹ ≤ ∑ x : (SetLike.coe S : Set α), (#(G.neighborFinset x \ S) : ℝ) *
        ∫ y, (((y ⟨o, hS⟩ : ℤˣ) : ℤ) : ℝ) * (((y x : ℤˣ) : ℤ) : ℝ)
          ∂Measure.count.tilted ((G.induce (SetLike.coe S : Set α)).isingEnergy 0 fun _ ↦ β)) :
    (1 - m ^ 2) * log (β₂ / β₁) ≤ m ^ 2 := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ
  let I := {Λ : Finset α // insert o (G.neighborFinset o) ⊆ Λ}
  have : Nonempty I := ⟨⟨_, Subset.rfl⟩⟩
  have : IsDirected I (· ≤ ·) := ⟨fun a b ↦
    ⟨⟨a.val ∪ b.val, a.property.trans subset_union_left⟩, subset_union_left (s₂ := b.val),
      subset_union_right (s₁ := a.val)⟩⟩
  have hoI (Λ : I) : o ∈ Λ.val := Λ.property (mem_insert_self _ _)
  set inner : I → Finset α := fun Λ ↦ {x ∈ Λ.val | G.neighborFinset x ⊆ Λ.val} with hinner
  have hsub (Λ : I) : inner Λ ⊆ Λ.val := filter_subset _ _
  have hint (Λ : I) : ∀ x ∈ inner Λ, G.neighborFinset x ⊆ Λ.val := fun x hx ↦ (mem_filter.1 hx).2
  have hoi (Λ : I) : o ∈ inner Λ :=
    mem_filter.2 ⟨hoI Λ, (subset_insert _ _).trans Λ.property⟩
  set F : I → ℝ → ℝ := fun Λ β ↦ M⟪⟨o, hoI Λ⟩⟫[Λ.val, β, h] with hF
  set F' : I → ℝ → ℝ := fun Λ β ↦ M⟪⟨o, hoi Λ⟩⟫[inner Λ, β, h] with hF'
  have h01 (Λ : I) {β : ℝ} (hβ0 : 0 ≤ β) : 0 ≤ F Λ β ∧ F Λ β ≤ 1 ∧ 0 ≤ F' Λ β ∧ F' Λ β ≤ 1 :=
    have h1 := magnetization_bounds G (Subset.refl Λ.val) hβ0 le_rfl hh.le ⟨o, hoI Λ⟩
    have h2 := magnetization_bounds G (Subset.refl (inner Λ)) hβ0 le_rfl hh.le ⟨o, hoi Λ⟩
    ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩
  have hlim (β : ℝ) (hβ0 : 0 ≤ β) := exists_tendsto_magnetization G o hβ0 hh.le
  choose! L hFL hF'L hle hleast using hlim
  have hLm : L β₂ = m := by
    refine le_antisymm (hleast _ hβ₂.le _ fun Λ _ ↦ hm Λ _) (le_of_forall_lt fun c hc ↦ ?_)
    obtain ⟨Λ, hoΛ, hc'⟩ := hlub c hc
    exact hc'.trans_le (hle _ hβ₂.le Λ hoΛ)
  have hε : Tendsto (fun Λ ↦ ∫ β in β₁..β₂, Δ / h * (F Λ β - F' Λ β)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in β₁..β₂, (0 : ℝ) by simp]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Δ / h)
      (.of_forall fun Λ ↦ ?_) (.of_forall fun Λ ↦ .of_forall fun β hb ↦ ?_)
      intervalIntegrable_const (.of_forall fun β hb ↦ ?_)
    · exact (((contDiff_magnetization G _ h _).continuous.sub
        (contDiff_magnetization G _ h _).continuous).const_mul _).aestronglyMeasurable
    all_goals
      rw [Set.uIoc_of_le hβ] at hb
      have hβ0 : 0 ≤ β := hβ₁.le.trans hb.1.le
    · obtain ⟨a, b, c, d⟩ := h01 Λ hβ0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Δ / h)]
      exact mul_le_of_le_one_right (by positivity) (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
    · have := ((hFL β hβ0).sub (hF'L β hβ0)).const_mul (Δ / h)
      rw [sub_self, mul_zero] at this
      exact this
  have key := le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hε)
    (((hFL β₂ hβ₂.le).sub (hFL β₁ hβ₁.le)).const_mul m) fun Λ : I ↦
      one_sub_sq_mul_log_sub_integral_le G hΔ Λ.val (inner Λ) (hsub Λ) (hint Λ) hβ₁ hβ hh
        (hoi Λ) (hm _) hflux
  rw [sub_zero, hLm] at key
  have h0 : 0 ≤ L β₁ := (h01 (Classical.arbitrary I) hβ₁.le).1.trans
    (hle _ hβ₁.le _ (hoI _))
  have hm0 : 0 ≤ m := hLm ▸ (h01 (Classical.arbitrary I) hβ₂.le).1.trans
    (hle _ hβ₂.le _ (hoI _))
  nlinarith [mul_nonneg hm0 h0]

end SimpleGraph

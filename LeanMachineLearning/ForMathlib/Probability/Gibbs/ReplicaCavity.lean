/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.UniformlyBounded
import LeanMachineLearning.ForMathlib.Probability.Gibbs.CavityPath
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDifferenceComparison
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairAverageTilted
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import TauCeti.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPLinear
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartition

/-!
# The cavity derivative for a replica Gibbs average

`Gibbs/CavityPath.lean` differentiates the expected Gibbs average of one observable `f` on a
single base space. Here the observable is a function `F` of `|R|` replicas, and the replica
bookkeeping of Eq. (1.376) is carried out: the base space is `Option (Option R) → α` (the old
replicas `some (some a)` and two fresh ones `some none` and `none`), the energy is summed over
all replicas, and the covariance `⟨Y_k X_l⟩ - ⟨Y_k⟩⟨X_l⟩` is rewritten by
`integral_replica_cov_identity` as a combination of averages over `|R| + 1` replicas.

The disorder enters this derivative only through the kernel
`H = ∑ₖₗ sₖ'(t) sₗ(t) 𝔼[Zₖ Zₗ] Xₖ ⊗ Xₗ`: if `H` is symmetric, the derivative is
`2 𝔼 replicaPairAverage F H + 𝔼 replicaDiff F H₁`, where `H₁` is the diagonal of `H` plus the
derivative of the deterministic part of the energy.

## Main statements

* `MeasureTheory.hasDerivAt_integral_gibbs_replica_cavity_path`: the derivative as a covariance sum.
* `MeasureTheory.hasDerivAt_integral_gibbs_replica_kernel_path`: the derivative through the kernel.
* `MeasureTheory.abs_two_mul_integral_replicaPairAverage_add_le` and
  `MeasureTheory.abs_two_mul_integral_replicaPairAverage_add_le_integral_abs`: bounds for it.
* `MeasureTheory.continuous_integral_gibbs_replica_path`: continuity, also at the endpoints.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped BigOperators

namespace MeasureTheory

variable {α K Ks R : Type*} [MeasurableSpace α] [Fintype K] [Fintype Ks] [Fintype R]
  {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]

omit [NeZero μ] in
/-- A product of Gibbs laws with a linear energy is the Gibbs law on the replicas whose features are
the sums over the replicas. -/
theorem pi_tilted_linear_sum_elim {ι : Type*} [Fintype ι] {D : α → ℝ} {X : K → α → ℝ}
    {Xs : Ks → α → ℝ} (z : K ⊕ Ks → ℝ) :
    (Measure.pi fun _ : ι => μ).tilted (fun σ => ∑ i, D (σ i) + ∑ l, z l *
        Sum.elim (fun k σ => ∑ i, X k (σ i)) (fun j σ => ∑ i, Xs j (σ i)) l σ) =
      Measure.pi fun _ : ι => μ.tilted fun a => D a + ∑ k, z (.inl k) * X k a +
        ∑ j, z (.inr j) * Xs j a := by
  rw [Measure.pi_tilted]
  congr 1
  funext σ
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum,
    Finset.sum_add_distrib, add_assoc]
  rw [Finset.sum_comm (s := (Finset.univ : Finset K)),
    Finset.sum_comm (s := (Finset.univ : Finset Ks))]

omit [MeasurableSpace α] in
/-- The replica combination `F · (∑ₐ h(σᵃ) - |R| h(σ^{n+1}))` is bounded when `F` and `h` are. -/
private theorem abs_mul_replica_combination_le {F : (R → α) → ℝ} {h : α → ℝ} {M B : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M) (hhb : ∀ a, |h a| ≤ B) (τ : Option R → α) :
    |(F fun a => τ (some a)) * (∑ a, h (τ (some a)) - Fintype.card R * h (τ none))| ≤
      M * (Fintype.card R * B + Fintype.card R * B) := by
  refine abs_mul_le_mul_of_abs_le (hFb _) ((abs_sub _ _).trans (add_le_add
    (Finset.abs_sum_le_card_mul_of_abs_le _ fun a => hhb _) ?_))
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (hhb _) (Nat.cast_nonneg _)

/-- A bilinear form of two linear combinations. -/
private theorem sum_sum_mul_sum_mul_sum {J : Type*} [Fintype J] (w : K → K → ℝ) (a b : J → ℝ)
    (X : K → J → ℝ) :
    ∑ k, ∑ l, w k l * ((∑ i, a i * X k i) * ∑ j, b j * X l j) =
      ∑ i, ∑ j, a i * b j * ∑ k, ∑ l, w k l * (X k i * X l j) := by
  calc _ = ∑ p : K × K, ∑ r : J × J,
        a r.1 * b r.2 * (w p.1 p.2 * (X p.1 r.1 * X p.2 r.2)) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        simp only [Fintype.sum_prod_type, Finset.mul_sum]

section Pattern

variable (ν : Measure α) [IsProbabilityMeasure ν] {F : (R → α) → ℝ} {M : ℝ}

omit [IsFiniteMeasure μ] [NeZero μ]

omit [MeasurableSpace α] in
/-- The two replica combinations of a bounded function of one replica are bounded. -/
private theorem exists_abs_replica_sums_le {h : α → ℝ} (hh : ∃ B, ∀ a, |h a| ≤ B) :
    (∃ C, ∀ σ : Option (Option R) → α,
      |∑ a, h (σ (some (some a))) - Fintype.card R * h (σ (some none))| ≤ C) ∧
    ∃ C, ∀ σ : Option (Option R) → α,
      |∑ o : Option R, h (σ (some o)) - (Fintype.card R + 1) * h (σ none)| ≤ C := by
  have hb (i : Option (Option R)) : ∃ B, ∀ σ : Option (Option R) → α, |h (σ i)| ≤ B :=
    ⟨_, fun σ => hh.choose_spec _⟩
  exact ⟨exists_abs_le_sub (exists_abs_le_sum _ fun _ _ => hb _)
      (exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩ (hb _)),
    exists_abs_le_sub (exists_abs_le_sum _ fun _ _ => hb _)
      (exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩ (hb _))⟩

/-- The replica difference as an average over `|R| + 2` replicas, the last of which is not used. -/
private theorem integral_pi_option_option_eq_replicaDiff (hF : Measurable F) (hFb : ∀ σ, |F σ| ≤ M)
    {h : α → ℝ} (hh : Measurable h) {B : ℝ} (hhb : ∀ a, |h a| ≤ B) :
    ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) *
        (∑ a, h (σ (some (some a))) - Fintype.card R * h (σ (some none))) ∂(Measure.pi fun _ => ν) =
      replicaDiff ν F h := by
  rw [replicaDiff_eq_integral ν F hF hFb h hh hhb]
  exact integral_pi_comp_injective ν (Option.some_injective (Option R))
    (fun σ => F (fun j => σ (some j)) * (∑ i, h (σ (some i)) - Fintype.card R * h (σ none)))
    ((hF.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable

/-- For an observable `F` of the replicas `R` and a function `h` of one replica, the combination
`∑ₒ h(σₒ) - (|R| + 1) h(σ_{n+2})` over `|R| + 1` replicas gives the replica difference: one of the
two fresh replicas integrates out. -/
theorem integral_replica_pattern_single_eq_replicaDiff (hF : Measurable F) (hFb : ∀ σ, |F σ| ≤ M)
    {h : α → ℝ} (hh : Measurable h) {B : ℝ} (hhb : ∀ a, |h a| ≤ B) :
    ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) *
        (∑ o : Option R, h (σ (some o)) - (Fintype.card R + 1) * h (σ none))
        ∂(Measure.pi fun _ => ν) = replicaDiff ν F h := by
  have hI (g : (Option (Option R) → α) → ℝ) (hg : Measurable g) (hgb : ∃ B, ∀ σ, |g σ| ≤ B) :
      Integrable (fun σ => F (fun a => σ (some (some a))) * g σ)
        (Measure.pi fun _ : Option (Option R) => ν) :=
    integrable_of_measurable_bound ((hF.comp (by fun_prop)).mul hg) fun σ =>
      abs_mul_le_mul_of_abs_le (hFb _) (hgb.choose_spec σ)
  have hf (r : Option (Option R)) (hr : ∀ a : R, some (some a) ≠ r) :=
    integral_pi_fresh_replica_mul ν (e := fun a : R => some (some a))
      ((Option.some_injective _).comp (Option.some_injective _)) hr F h
      hF.aestronglyMeasurable hh.aestronglyMeasurable
  have hb := exists_abs_replica_sums_le (R := R) ⟨B, hhb⟩
  rw [← integral_pi_option_option_eq_replicaDiff ν hF hFb hh hhb, ← sub_eq_zero,
    ← integral_sub (hI _ (by fun_prop) hb.2) (hI _ (by fun_prop) hb.1)]
  · refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans
      ((integral_sub ((hI (fun σ => h (σ (some none))) (by fun_prop) ⟨B, fun _ => hhb _⟩).const_mul
        ((Fintype.card R : ℝ) + 1)) ((hI (fun σ => h (σ none)) (by fun_prop)
          ⟨B, fun _ => hhb _⟩).const_mul ((Fintype.card R : ℝ) + 1))).trans ?_)
    · simp only [Fintype.sum_option]
      ring
    · rw [integral_const_mul, integral_const_mul, (hf none fun a => by simp).trans
        (hf (some none) fun a => by simp).symm, sub_self]

omit [MeasurableSpace α] in
/-- For a symmetric kernel `H`, the bilinear replica combination of Eq. (1.376) is twice the pair
combination of `H`, plus the one-replica combination of its diagonal, plus a term that changes sign
when the two fresh replicas are exchanged. -/
private theorem sum_replica_pattern_eq [LinearOrder R] {H : α → α → ℝ}
    (hHs : ∀ x y, H x y = H y x) (σ : Option (Option R) → α) :
    (∑ a, ∑ o : Option R, H (σ (some (some a))) (σ (some o))) -
        (Fintype.card R + 1) * ∑ a, H (σ (some (some a))) (σ none) -
        Fintype.card R * ∑ o : Option R, H (σ (some none)) (σ (some o)) +
        Fintype.card R * (Fintype.card R + 1) * H (σ (some none)) (σ none) =
      2 * replicaPairCombination H σ +
        (∑ a, H (σ (some (some a))) (σ (some (some a))) -
          Fintype.card R * H (σ (some none)) (σ (some none))) +
        (Fintype.card R + 1) *
          ∑ r : R, (H (σ (some (some r))) (σ (some none)) - H (σ (some (some r))) (σ none)) := by
  have h := sum_sum_offDiag_eq_two_sum_lt
    (fun a b : R => H (σ (some (some a))) (σ (some (some b)))) fun a b => hHs _ _
  have h' : ∑ a : R, ∑ b : R, H (σ (some (some a))) (σ (some (some b))) =
      (∑ a : R, ∑ b : R, if a = b then 0 else H (σ (some (some a))) (σ (some (some b)))) +
        ∑ a : R, H (σ (some (some a))) (σ (some (some a))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fintype.sum_ite_eq a fun b => H (σ (some (some a))) (σ (some (some b))),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp only [zero_add, add_zero]
  simp only [replicaPairCombination_eq, Fintype.sum_option, Finset.sum_add_distrib, h', h,
    Finset.sum_sub_distrib, hHs (σ (some none)) (σ (some (some _)))]
  ring

/-- **The replica pattern of Eq. (1.376).** For a symmetric bounded kernel `H`, the average of `F`
times the bilinear replica combination of `H` with the coefficients `1`, `-n`, `0` in the first
variable and `1`, `1`, `-(n + 1)` in the second one is twice the pair average of `H` plus the
replica difference of its diagonal. -/
theorem integral_replica_pattern_eq_replicaPairAverage [LinearOrder R] (hF : Measurable F)
    (hFb : ∀ σ, |F σ| ≤ M)
    {H : α → α → ℝ} (hH : Measurable fun p : α × α => H p.1 p.2) {B : ℝ}
    (hHb : ∀ x y, |H x y| ≤ B) (hHs : ∀ x y, H x y = H y x) :
    ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) *
        ((∑ a, ∑ o : Option R, H (σ (some (some a))) (σ (some o))) -
          (Fintype.card R + 1) * ∑ a, H (σ (some (some a))) (σ none) -
          Fintype.card R * ∑ o : Option R, H (σ (some none)) (σ (some o)) +
          Fintype.card R * (Fintype.card R + 1) * H (σ (some none)) (σ none))
        ∂(Measure.pi fun _ => ν) =
      2 * replicaPairAverage ν F H + replicaDiff ν F fun x => H x x := by
  have hHm (i j : Option (Option R)) : Measurable fun σ : Option (Option R) → α => H (σ i) (σ j) :=
    hH.comp (f := fun σ : Option (Option R) → α => (σ i, σ j)) (by fun_prop)
  have hHd : Measurable fun x => H x x := hH.comp (f := fun x => (x, x)) (by fun_prop)
  have hI (g : (Option (Option R) → α) → ℝ) (hg : Measurable g) (hgb : ∃ B, ∀ σ, |g σ| ≤ B) :
      Integrable (fun σ => F (fun a => σ (some (some a))) * g σ)
        (Measure.pi fun _ : Option (Option R) => ν) :=
    integrable_of_measurable_bound ((hF.comp (by fun_prop)).mul hg) fun σ =>
      abs_mul_le_mul_of_abs_le (hFb _) (hgb.choose_spec σ)
  have hI₁ := hI (replicaPairCombination H) (measurable_replicaPairCombination hH)
    (exists_abs_replicaPairCombination_le ⟨B, hHb⟩)
  have hI₂ := hI (fun σ => ∑ a, H (σ (some (some a))) (σ (some (some a))) -
    Fintype.card R * H (σ (some none)) (σ (some none))) (by fun_prop) (exists_abs_le_sub
      (exists_abs_le_sum _ fun _ _ => ⟨B, fun _ => hHb _ _⟩)
      (exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩ ⟨B, fun _ => hHb _ _⟩))
  have hI₃ (r : R) (i : Option (Option R)) :=
    hI (fun σ => H (σ (some (some r))) (σ i)) (hHm _ _) ⟨B, fun _ => hHb _ _⟩
  have hI₄ := hI (fun σ => ∑ r : R, (H (σ (some (some r))) (σ (some none)) -
    H (σ (some (some r))) (σ none))) (by fun_prop) (exists_abs_le_sum _ fun _ _ =>
      exists_abs_le_sub ⟨B, fun _ => hHb _ _⟩ ⟨B, fun _ => hHb _ _⟩)
  -- the two fresh replicas can be exchanged
  have h0 : ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) *
      ∑ r : R, (H (σ (some (some r))) (σ (some none)) - H (σ (some (some r))) (σ none))
        ∂(Measure.pi fun _ => ν) = 0 := by
    simp only [Finset.mul_sum, mul_sub]
    rw [integral_finsetSum _ fun r _ => ?_]
    · refine Finset.sum_eq_zero fun r _ => ?_
      rw [integral_sub (hI₃ r _) (hI₃ r _), integral_replica_swap_fresh ν F hF hH, sub_self]
    · exact (hI₃ r _).sub (hI₃ r _)
  have hsum := (integral_add ((hI₁.const_mul 2).add hI₂) (hI₄.const_mul (Fintype.card R + 1))).trans
    (congrArg₂ (· + ·) (integral_add (hI₁.const_mul 2) hI₂) (integral_const_mul _ _))
  have hdiag := integral_pi_option_option_eq_replicaDiff ν hF hFb hHd fun x => hHb x x
  refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans (hsum.trans ?_)
  · simp only [sum_replica_pattern_eq hHs, Pi.add_apply]
    ring
  · rw [h0, hdiag, integral_const_mul, replicaPairAverage_eq]
    ring

/-- **The replica pattern for a linear energy.** If the symmetric kernel is
`H = ∑ₖₗ wₖₗ Xₖ ⊗ Xₗ` with bounded features `Xₖ`, the averages of `F` times the products of the two
replica combinations of `Xₖ` and `Xₗ`, summed with the weights `wₖₗ`, are twice the pair average of
`H` plus the replica difference of its diagonal. -/
theorem sum_sum_mul_integral_replica_pattern [LinearOrder R] (hF : Measurable F)
    (hFb : ∀ σ, |F σ| ≤ M) {X : K → α → ℝ} (hX : ∀ k, Measurable (X k)) {B : ℝ}
    (hXb : ∀ k a, |X k a| ≤ B) (w : K → K → ℝ) {H : α → α → ℝ}
    (hH : ∀ x y, H x y = ∑ k, ∑ l, w k l * (X k x * X l y)) (hHs : ∀ x y, H x y = H y x) :
    ∑ k, ∑ l, w k l * ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) *
          (∑ a, X k (σ (some (some a))) - Fintype.card R * X k (σ (some none))) *
        (∑ o : Option R, X l (σ (some o)) - (Fintype.card R + 1) * X l (σ none))
        ∂(Measure.pi fun _ => ν) =
      2 * replicaPairAverage ν F H + replicaDiff ν F fun x => H x x := by
  have hHm : Measurable fun p : α × α => H p.1 p.2 := by
    simp only [hH]
    fun_prop
  have hHb : ∃ B, ∀ p : α × α, |H p.1 p.2| ≤ B := by
    simp only [hH]
    exact exists_abs_le_sum _ fun k _ => exists_abs_le_sum _ fun l _ => exists_abs_le_mul
      ⟨_, fun _ ↦ le_rfl⟩ (exists_abs_le_mul ⟨B, fun p => hXb k _⟩ ⟨B, fun p => hXb l _⟩)
  have hI (k l : K) : Integrable (fun σ : Option (Option R) → α => w k l *
      (F (fun a => σ (some (some a))) *
          (∑ a, X k (σ (some (some a))) - Fintype.card R * X k (σ (some none))) *
        (∑ o : Option R, X l (σ (some o)) - (Fintype.card R + 1) * X l (σ none))))
      (Measure.pi fun _ => ν) := by
    obtain ⟨C, hC⟩ := exists_abs_le_mul (exists_abs_le_mul (f := fun σ : Option (Option R) → α =>
      F fun a => σ (some (some a))) ⟨M, fun σ => hFb _⟩ (exists_abs_replica_sums_le ⟨B, hXb k⟩).1)
        (exists_abs_replica_sums_le ⟨B, hXb l⟩).2
    exact (integrable_of_measurable_bound (((hF.comp (by fun_prop)).mul (by fun_prop)).mul
      (by fun_prop)) hC).const_mul _
  rw [← integral_replica_pattern_eq_replicaPairAverage ν hF hFb hHm
    (fun x y => hHb.choose_spec (x, y)) hHs]
  simp only [← integral_const_mul]
  simp only [← integral_finsetSum _ fun l _ => hI _ l]
  rw [← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI k l]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have h := sum_sum_mul_sum_mul_sum w
    (fun i : Option (Option R) => i.elim 0 fun o => o.elim (-(Fintype.card R : ℝ)) fun _ => 1)
    (fun j : Option (Option R) => j.elim (-((Fintype.card R : ℝ) + 1)) fun _ => 1)
    fun k i => X k (σ i)
  simp only [← hH] at h
  simp only [Fintype.sum_option (α := Option R), Option.elim, zero_mul, one_mul, zero_add] at h
  simp only [Fintype.sum_option (α := R), one_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hl (k l : K) (a b c : ℝ) : w k l * (a * b * c) = a * (w k l * (b * c)) := by ring
  simp only [hl, ← Finset.mul_sum]
  refine congrArg _ (Eq.trans ?_ (h.trans ?_))
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Fintype.sum_option]
    ring
  · simp only [Fintype.sum_option, Finset.sum_add_distrib, Finset.sum_const_zero]
    ring

end Pattern

omit [NeZero μ] in
/-- **The replica pattern averaged over the disorder.** For the Gibbs measures `μ.tilted (E ω)`,
the Gaussian and the deterministic term of the cavity derivative, with weights `wₖₗ` and `dⱼ`, are
`2 𝔼 replicaPairAverage F H + 𝔼 replicaDiff F H₁`, where `H = ∑ₖₗ wₖₗ Xₖ ⊗ Xₗ` is symmetric and
`H₁(x) = H(x, x) + ∑ⱼ dⱼ X'ⱼ(x)`. -/
theorem sum_mul_integral_replica_pattern_tilted [LinearOrder R] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {F : (R → α) → ℝ} (hF : Measurable F)
    {M : ℝ} (hFb : ∀ σ, |F σ| ≤ M) {X : K → α → ℝ} {Xs : Ks → α → ℝ} (hX : ∀ k, Measurable (X k))
    (hXs : ∀ j, Measurable (Xs j)) {B : ℝ} (hXb : ∀ k a, |X k a| ≤ B) (hXsb : ∀ j a, |Xs j a| ≤ B)
    (w : K → K → ℝ) (d : Ks → ℝ) {H : α → α → ℝ}
    (hH : ∀ x y, H x y = ∑ k, ∑ l, w k l * (X k x * X l y)) (hHs : ∀ x y, H x y = H y x)
    {H₁ : α → ℝ} (hH₁ : ∀ x, H₁ x = H x x + ∑ j, d j * Xs j x) :
    ∑ k, ∑ l, w k l * ∫ ω, ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) *
            (∑ a, X k (σ (some (some a))) - Fintype.card R * X k (σ (some none))) *
          (∑ o : Option R, X l (σ (some o)) - (Fintype.card R + 1) * X l (σ none))
          ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P +
        ∑ j, d j * ∫ ω, ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) *
          (∑ o : Option R, Xs j (σ (some o)) - (Fintype.card R + 1) * Xs j (σ none))
          ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P =
      2 * ∫ ω, replicaPairAverage (μ.tilted (E ω)) F H ∂P +
        ∫ ω, replicaDiff (μ.tilted (E ω)) F H₁ ∂P := by
  have hHm : Measurable fun p : α × α => H p.1 p.2 := by
    simp only [hH]
    fun_prop
  have hHb : ∃ B, ∀ p : α × α, |H p.1 p.2| ≤ B := by
    simp only [hH]
    exact exists_abs_le_sum _ fun k _ => exists_abs_le_sum _ fun l _ => exists_abs_le_mul
      ⟨_, fun _ ↦ le_rfl⟩ (exists_abs_le_mul ⟨B, fun p => hXb k _⟩ ⟨B, fun p => hXb l _⟩)
  have hHd : Measurable fun x => H x x := hHm.comp (f := fun x => (x, x)) (by fun_prop)
  obtain rfl : H₁ = fun x => H x x + ∑ j, d j * Xs j x := funext hH₁
  have hH₁m : Measurable fun x => H x x + ∑ j, d j * Xs j x := hHd.add (by fun_prop)
  obtain ⟨B₁, hB₁⟩ : ∃ B, ∀ x, |H x x + ∑ j, d j * Xs j x| ≤ B :=
    exists_abs_le_add ⟨_, fun x => hHb.choose_spec (x, x)⟩ (exists_abs_le_sum _ fun j _ =>
      exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩ ⟨B, hXsb j⟩)
  have hXsi (ω : Ω) (j : Ks) : Integrable (fun x => d j * Xs j x) (μ.tilted (E ω)) :=
    (integrable_of_measurable_bound (hXs j) (hXsb j)).const_mul _
  have hint {G : (Option (Option R) → α) → ℝ} (hG : Measurable G) (hGb : ∃ B, ∀ x, |G x| ≤ B) :
      Integrable (fun ω => ∫ x, G x ∂(Measure.pi fun _ => μ.tilted (E ω))) P :=
    integrable_integral_pi_tilted hE (hG.comp measurable_snd) fun _ => hGb.choose_spec
  have hFm : Measurable fun σ : Option (Option R) → α => F fun a => σ (some (some a)) :=
    hF.comp (by fun_prop)
  have hFb' : ∃ B, ∀ σ : Option (Option R) → α, |F fun a => σ (some (some a))| ≤ B :=
    ⟨M, fun σ => hFb _⟩
  have hbX (k : K) := exists_abs_replica_sums_le (R := R) ⟨B, hXb k⟩
  have hI₁ (k l : K) := (hint ((hFm.mul (by fun_prop)).mul (by fun_prop)) (exists_abs_le_mul
    (exists_abs_le_mul hFb' (hbX k).1) (hbX l).2)).const_mul (w k l)
  have hI₂ (j : Ks) := (hint (hFm.mul (by fun_prop)) (exists_abs_le_mul hFb'
    (exists_abs_replica_sums_le (R := R) ⟨B, hXsb j⟩).2)).const_mul (d j)
  simp only [Pi.mul_apply] at hI₁ hI₂
  simp only [← integral_const_mul (μ := P), ← integral_finsetSum _ fun l _ => hI₁ _ l]
  rw [← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI₁ k l,
    ← integral_finsetSum _ fun j _ => hI₂ j, ← integral_add (integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => hI₁ k l) (integrable_finsetSum _ fun j _ => hI₂ j),
    ← integral_add ((integrable_replicaPairAverage_tilted_of_bound hE (U := fun _ => H)
      (hHm.comp measurable_snd) (fun _ a b => hHb.choose_spec (a, b)) hF hFb).const_mul 2)
      (integrable_replicaDiff_tilted_of_bound hE (hH₁m.comp measurable_snd) (fun _ => hB₁) hF hFb)]
  -- the identity for one realization of the disorder
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  rw [replicaDiff_add _ F hF.aestronglyMeasurable hFb
    (integrable_of_measurable_bound hHd fun x => hHb.choose_spec (x, x))
    (integrable_finsetSum _ fun j _ => hXsi ω j),
    replicaDiff_finset_sum _ F hF.aestronglyMeasurable hFb _ _ fun j _ => hXsi ω j, ← add_assoc,
    ← sum_sum_mul_integral_replica_pattern (μ.tilted (E ω)) hF hFb hX hXb w hH hHs]
  simp only [replicaDiff_const_mul,
    ← integral_replica_pattern_single_eq_replicaDiff (μ.tilted (E ω)) hF hFb (hXs _) (hXsb _)]

/-- **The cavity derivative of a replica Gibbs average** (Proposition 1.12.4, before the
overlap algebra). For `F` a bounded measurable function of the replicas `R` and the Gibbs measure
`ν_{r,ω} = μ.tilted (D + ∑ₖ sₖ(r) Zₖ(ω) Xₖ + ∑ⱼ cⱼ(r) X'ⱼ)` of the energy, the derivative of
`r ↦ 𝔼 ⟨F⟩_{r}` is the Gaussian covariance sum of the single-replica statement, with `Yₖ` the
replica combination `F · (∑ₐ Xₖ(σᵃ) - |R| Xₖ(σ^{n+1}))`, and covariances rewritten over the
replicas `Option R`. -/
theorem hasDerivAt_integral_gibbs_replica_cavity_path {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : α → ℝ} {X : K → α → ℝ} {Xs : Ks → α → ℝ}
    {F : (R → α) → ℝ} {Eb B M : ℝ}
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hXs : ∀ j, Measurable (Xs j))
    (hF : Measurable F)
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hXsb : ∀ j a, |Xs j a| ≤ B)
    (hFb : ∀ σ, |F σ| ≤ M)
    {Z : K → Ω → ℝ} (hZ : HasGaussianLaw (fun ω k => Z k ω) P)
    (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0)
    {s s' : K → ℝ → ℝ} {c c' : Ks → ℝ → ℝ} {t δ C : ℝ} (hδ : 0 < δ)
    (hs : ∀ k, ∀ r ∈ Metric.ball t δ, HasDerivAt (s k) (s' k r) r)
    (hc : ∀ j, ∀ r ∈ Metric.ball t δ, HasDerivAt (c j) (c' j r) r)
    (hsC : ∀ k, ∀ r ∈ Metric.ball t δ, |s' k r| ≤ C)
    (hcC : ∀ j, ∀ r ∈ Metric.ball t δ, |c' j r| ≤ C) :
    HasDerivAt (fun r => ∫ ω, ∫ σ : R → α, F σ ∂(Measure.pi fun _ : R => μ.tilted
        fun a => D a + ∑ k, s k r * Z k ω * X k a + ∑ j, c j r * Xs j a) ∂P)
      (∑ k, ∑ l, s' k t * s l t * (∫ ω, Z k ω * Z l ω ∂P) * ∫ ω,
          ∫ σ : Option (Option R) → α, (F fun a => σ (some (some a))) *
              (∑ a, X k (σ (some (some a))) - Fintype.card R * X k (σ (some none))) *
            (∑ o : Option R, X l (σ (some o)) - (Fintype.card R + 1) * X l (σ none))
            ∂(Measure.pi fun _ : Option (Option R) => μ.tilted
              fun a => D a + ∑ k', s k' t * Z k' ω * X k' a + ∑ j', c j' t * Xs j' a) ∂P +
        ∑ j, c' j t * ∫ ω,
          ∫ σ : Option (Option R) → α, (F fun a => σ (some (some a))) *
              (∑ o : Option R, Xs j (σ (some o)) - (Fintype.card R + 1) * Xs j (σ none))
            ∂(Measure.pi fun _ : Option (Option R) => μ.tilted
              fun a => D a + ∑ k', s k' t * Z k' ω * X k' a + ∑ j', c j' t * Xs j' a) ∂P) t := by
  have := hZ.isProbabilityMeasure
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hFb fun _ => a₀)
  have hFm : Measurable fun τ : Option R → α => F fun a => τ (some a) := hF.comp (by fun_prop)
  have hHm (k : K) : Measurable fun τ : Option R → α => (F fun a => τ (some a)) *
      (∑ a, X k (τ (some a)) - Fintype.card R * X k (τ none)) :=
    hFm.mul ((Finset.measurable_sum _ fun a _ => (hX k).comp (measurable_pi_apply _)).sub
      (((hX k).comp (measurable_pi_apply _)).const_mul _))
  have hs' : Measurable fun (σ : Option (Option R) → α) (o : Option R) => σ (some o) := by fun_prop
  have h := hasDerivAt_integral_gibbs_cavity_path
    (μ := Measure.pi fun _ : Option (Option R) => μ) (D := fun σ => ∑ i, D (σ i))
    (X := fun k σ => ∑ i, X k (σ i)) (Xs := fun j σ => ∑ i, Xs j (σ i))
    (B := Fintype.card (Option (Option R)) * B)
    (f := fun σ => F fun a => σ (some (some a)))
    (Y := fun k σ => (F fun a => σ (some (some a))) *
      (∑ a, X k (σ (some (some a))) - Fintype.card R * X k (σ (some none))))
    (by fun_prop) (fun k => by fun_prop)
    (fun j => by fun_prop) (hFm.comp hs') (fun k => (hHm k).comp hs')
    (fun σ => Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hDb (σ i))
    (fun k σ => Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hXb k (σ i))
    (fun j σ => Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hXsb j (σ i))
    (fun σ => hFb _) (fun k σ => abs_mul_replica_combination_le hFb (hXb k) fun o => σ (some o))
    (fun k z => by
      rw [pi_tilted_linear_sum_elim]
      exact integral_replica_combination_eq_cov _ F (X k) hF hFb (hX k) (hXb k))
    hZ hmean hδ hs hc hsC hcC
  simp only [pi_tilted_linear_sum_elim, Sum.elim_inl, Sum.elim_inr] at h
  have hprob (r : ℝ) (ω : Ω) : IsProbabilityMeasure (μ.tilted
      fun a => D a + ∑ k, s k r * Z k ω * X k a + ∑ j, c j r * Xs j a) := by
    refine isProbabilityMeasure_tilted ?_
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc] using
      integrable_exp_linear (μ := μ) (X := Sum.elim X Xs) hD (Sum.forall.2 ⟨hX, hXs⟩) hDb
        (Sum.forall.2 ⟨hXb, hXsb⟩) (Sum.elim (fun k => s k r * Z k ω) fun j => c j r)
  have hFR (ν : Measure α) [IsProbabilityMeasure ν] :
      ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) ∂(Measure.pi fun _ => ν) =
        ∫ ρ : R → α, F ρ ∂(Measure.pi fun _ => ν) :=
    integral_pi_comp_injective ν (ρ := fun a : R => some (some a))
      ((Option.some_injective _).comp (Option.some_injective _)) F hF.aestronglyMeasurable
  simp only [hFR] at h
  refine h.congr_deriv (congrArg₂ _ ?_ ?_)
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [← integral_replica_cov_identity' _ _ (X l) (hHm k)
      (abs_mul_replica_combination_le hFb (hXb k)) (hX l) (hXb l)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← integral_replica_cov_identity' _ _ (Xs j) hFm (fun _ => hFb _) (hXs j) (hXsb j),
      hFR]

/-- **The cavity derivative as a pair average and a replica difference.** Let `F` be a bounded
observable of the replicas `R`, and let the energy be `∑ₖ sₖ(r) Zₖ Xₖ + ∑ⱼ cⱼ(r) X'ⱼ` with a
centered Gaussian vector `Z` and bounded features. The disorder enters the derivative only through
the kernel `H = ∑ₖₗ sₖ'(t) sₗ(t) 𝔼[Zₖ Zₗ] Xₖ ⊗ Xₗ`. If `H` is symmetric, then
`d/dt 𝔼⟨F⟩_t = 2 𝔼 replicaPairAverage F H + 𝔼 replicaDiff F H₁`, where the function
`H₁(x) = H(x, x) + ∑ⱼ cⱼ'(t) X'ⱼ(x)` of one replica collects the diagonal of `H` and the
deterministic part of the energy. -/
theorem hasDerivAt_integral_gibbs_replica_kernel_path [LinearOrder R] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : K → α → ℝ} {Xs : Ks → α → ℝ}
    (hX : ∀ k, Measurable (X k)) (hXs : ∀ j, Measurable (Xs j))
    (hXb : ∀ k, ∃ B, ∀ a, |X k a| ≤ B) (hXsb : ∀ j, ∃ B, ∀ a, |Xs j a| ≤ B)
    {F : (R → α) → ℝ} (hF : Measurable F) {M : ℝ} (hFb : ∀ σ, |F σ| ≤ M)
    {Z : K → Ω → ℝ} (hZ : HasGaussianLaw (fun ω k => Z k ω) P) (hZm : ∀ k, Measurable (Z k))
    (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0) {s s' : K → ℝ → ℝ} {c c' : Ks → ℝ → ℝ} {t : ℝ}
    (hs : ∀ k, ∀ᶠ r in 𝓝 t, HasDerivAt (s k) (s' k r) r) (hs' : ∀ k, ContinuousAt (s' k) t)
    (hc : ∀ j, ∀ᶠ r in 𝓝 t, HasDerivAt (c j) (c' j r) r) (hc' : ∀ j, ContinuousAt (c' j) t)
    {E : ℝ → Ω → α → ℝ}
    (hE : ∀ r ω a, E r ω a = ∑ k, s k r * Z k ω * X k a + ∑ j, c j r * Xs j a)
    {H : α → α → ℝ} (hH : ∀ x y, H x y =
      ∑ k, ∑ l, s' k t * s l t * (∫ ω, Z k ω * Z l ω ∂P) * (X k x * X l y))
    (hHs : ∀ x y, H x y = H y x) {H₁ : α → ℝ} (hH₁ : ∀ x, H₁ x = H x x + ∑ j, c' j t * Xs j x) :
    HasDerivAt (fun r => ∫ ω, ∫ σ : R → α, F σ ∂(Measure.pi fun _ : R => μ.tilted (E r ω)) ∂P)
      (2 * ∫ ω, replicaPairAverage (μ.tilted (E t ω)) F H ∂P +
        ∫ ω, replicaDiff (μ.tilted (E t ω)) F H₁ ∂P) t := by
  have := hZ.isProbabilityMeasure
  -- uniform bounds and a common ball
  choose BX hBX using hXb
  choose BXs hBXs using hXsb
  obtain ⟨B, hB⟩ := Finite.exists_le (Sum.elim BX BXs)
  obtain ⟨C, hC⟩ := Finite.exists_le (Sum.elim (fun k => |s' k t| + 1) fun j => |c' j t| + 1)
  have hev {f : ℝ → ℝ} (hf : ContinuousAt f t) : ∀ᶠ r in 𝓝 t, |f r| ≤ |f t| + 1 :=
    (hf.abs.eventually_lt_const (lt_add_one _)).mono fun _ => le_of_lt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((eventually_all.2 hs).and (eventually_all.2 fun k => hev (hs' k))).and
      ((eventually_all.2 hc).and (eventually_all.2 fun j => hev (hc' j))))
  have hd := hasDerivAt_integral_gibbs_replica_cavity_path (μ := μ) (D := fun _ => 0) (Eb := 0)
    measurable_const hX hXs hF (fun _ => abs_zero.le)
    (fun k a => (hBX k a).trans (hB (.inl k))) (fun j a => (hBXs j a).trans (hB (.inr j))) hFb hZ
    hmean hδ (fun k r hr => (hball r hr).1.1 k) (fun j r hr => (hball r hr).2.1 j)
    (fun k r hr => ((hball r hr).1.2 k).trans (hC (.inl k)))
    (fun j r hr => ((hball r hr).2.2 j).trans (hC (.inr j)))
  have hEe (r : ℝ) (ω : Ω) : (fun a => (0 : ℝ) + ∑ k, s k r * Z k ω * X k a + ∑ j, c j r * Xs j a) =
      E r ω := funext fun a => by rw [hE, zero_add]
  simp only [hEe] at hd
  refine hd.congr_deriv ?_
  have hEm : Measurable fun p : Ω × α => E t p.1 p.2 := by
    simp only [hE]
    fun_prop
  refine sum_mul_integral_replica_pattern_tilted hEm (fun ω => ?_) hF hFb hX hXs
    (fun k a => (hBX k a).trans (hB (.inl k))) (fun j a => (hBXs j a).trans (hB (.inr j)))
    (fun k l => s' k t * s l t * ∫ ω, Z k ω * Z l ω ∂P) (fun j => c' j t) hH hHs hH₁
  rw [← hEe]
  refine isProbabilityMeasure_tilted ?_
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc] using
    integrable_exp_linear (μ := μ) (X := Sum.elim X Xs) measurable_const
      (Sum.forall.2 ⟨hX, hXs⟩) (fun _ => (abs_zero (α := ℝ)).le)
      (Sum.forall.2 ⟨fun k a => (hBX k a).trans (hB (.inl k)),
        fun j a => (hBXs j a).trans (hB (.inr j))⟩)
      (Sum.elim (fun k => s k t * Z k ω) fun j => c j t)

omit [NeZero μ] in
/-- **Bounding a cavity derivative by its terms.** If the averages of `F` times the kernel `H` at
two different replicas are at most `b`, and the averages of `F` times `H₁` at one replica are at
most `b₁`, then `|2 𝔼 replicaPairAverage F H + 𝔼 replicaDiff F H₁| ≤ 4 n² b + 2 n b₁` for `n`
replicas. -/
theorem abs_two_mul_integral_replicaPairAverage_add_le [LinearOrder R] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {F : (R → α) → ℝ} (hF : Measurable F)
    {M : ℝ} (hFb : ∀ σ, |F σ| ≤ M) {H : α → α → ℝ} (hH : Measurable fun p : α × α => H p.1 p.2)
    {A : ℝ} (hHA : ∀ x y, |H x y| ≤ A) {H₁ : α → ℝ} (hH₁ : Measurable H₁) {A₁ : ℝ}
    (hH₁A : ∀ x, |H₁ x| ≤ A₁) {b b₁ : ℝ}
    (hb : ∀ i j, i ≠ j → |∫ ω, ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) *
      H (σ i) (σ j) ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P| ≤ b)
    (hb₁ : ∀ o : Option R, |∫ ω, ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) *
      H₁ (σ (some o)) ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P| ≤ b₁) :
    |2 * ∫ ω, replicaPairAverage (μ.tilted (E ω)) F H ∂P +
        ∫ ω, replicaDiff (μ.tilted (E ω)) F H₁ ∂P| ≤
      4 * (Fintype.card R : ℝ) ^ 2 * b + 2 * Fintype.card R * b₁ := by
  have h₁ : |∫ ω, replicaPairAverage (μ.tilted (E ω)) F H ∂P| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * b := by
    rw [integral_replicaPairAverage_tilted_eq_combination hE hF hFb (U := fun _ => H)
      (hH.comp measurable_snd) fun _ => hHA]
    exact abs_replicaPairCombination_scalar_le _ hb
  have hm (o : Option R) : Measurable fun σ : Option R → α => F (fun a => σ (some a)) * H₁ (σ o) :=
    (hF.comp (by fun_prop)).mul (hH₁.comp (measurable_pi_apply o))
  have ho (o : Option R) : |∫ ω, ∫ σ : Option R → α, F (fun a => σ (some a)) * H₁ (σ o)
      ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P| ≤ b₁ := by
    refine le_of_eq_of_le (congrArg _ (integral_congr_ae (ae_of_all _ fun ω => ?_))) (hb₁ o)
    exact (integral_pi_comp_injective (μ.tilted (E ω)) (Option.some_injective (Option R)) _
      (hm o).aestronglyMeasurable).symm
  have h₂ : |∫ ω, replicaDiff (μ.tilted (E ω)) F H₁ ∂P| ≤ 2 * Fintype.card R * b₁ := by
    rw [integral_replicaDiff_eq fun o => integrable_integral_pi_tilted hE
      ((hm o).comp measurable_snd) fun _ σ => abs_mul_le_mul_of_abs_le (hFb _) (hH₁A (σ o))]
    exact Finset.abs_sum_sub_card_mul_le_of_abs_le _ _ b₁ (fun r => ho (some r)) (ho none)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith

omit [NeZero μ] in
/-- **First-moment bound for a cavity derivative.** If the kernel `H` is at most `A` and the
function `H₁` is at most `A₁`, then `|2 𝔼 replicaPairAverage F H + 𝔼 replicaDiff F H₁|` is at most
`(4 n² A + 2 n A₁) 𝔼⟨|F|⟩` for an observable `F` of `n` replicas. -/
theorem abs_two_mul_integral_replicaPairAverage_add_le_integral_abs [LinearOrder R] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {F : (R → α) → ℝ} (hF : Measurable F)
    {M : ℝ} (hFb : ∀ σ, |F σ| ≤ M) {H : α → α → ℝ} (hH : Measurable fun p : α × α => H p.1 p.2)
    {A : ℝ} (hHA : ∀ x y, |H x y| ≤ A) {H₁ : α → ℝ} (hH₁ : Measurable H₁) {A₁ : ℝ}
    (hH₁A : ∀ x, |H₁ x| ≤ A₁) :
    |2 * ∫ ω, replicaPairAverage (μ.tilted (E ω)) F H ∂P +
        ∫ ω, replicaDiff (μ.tilted (E ω)) F H₁ ∂P| ≤
      (4 * (Fintype.card R : ℝ) ^ 2 * A + 2 * Fintype.card R * A₁) *
        ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P := by
  have hterm {G : (Option (Option R) → α) → ℝ} {c : ℝ} (hG : ∀ σ, |G σ| ≤ c) :
      |∫ ω, ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) * G σ
          ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P| ≤
        c * ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P := by
    have hFa : Measurable fun σ => |F σ| := continuous_abs.measurable.comp hF
    have hFab (σ : R → α) : |(|F σ|)| ≤ M := (abs_abs _).trans_le (hFb σ)
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    have hi : Integrable (fun ω => ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P :=
      integrable_integral_pi_tilted hE (hFa.comp measurable_snd) fun _ => hFab
    refine norm_integral_le_of_norm_le (hi.const_mul c) (ae_of_all _ fun ω => ?_)
    rw [← integral_pi_comp_injective (μ.tilted (E ω)) (ρ := fun a : R => some (some a))
      ((Option.some_injective _).comp (Option.some_injective R)) (fun σ => |F σ|)
      hFa.aestronglyMeasurable, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_of_measurable_bound
      (hFa.comp (by fun_prop)) fun σ => hFab _).const_mul c) (ae_of_all _ fun σ => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hG σ) (abs_nonneg _)
  refine (abs_two_mul_integral_replicaPairAverage_add_le hE hprob hF hFb hH hHA hH₁ hH₁A
    (fun i j _ => hterm fun σ => hHA (σ i) (σ j)) fun o => hterm fun σ =>
      hH₁A (σ (some o))).trans_eq ?_
  ring

/-- **Uniform bound for the cavity derivative**: with `|F| ≤ M`, `|H| ≤ A`, `|H₁| ≤ A₁` it is at
most `(4 n² A + 2 n A₁) M`. -/
theorem abs_two_mul_integral_replicaPairAverage_add_le_mul [LinearOrder R] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {F : (R → α) → ℝ} (hF : Measurable F)
    {M : ℝ} (hFb : ∀ σ, |F σ| ≤ M) {H : α → α → ℝ} (hH : Measurable fun p : α × α => H p.1 p.2)
    {A : ℝ} (hHA : ∀ x y, |H x y| ≤ A) {H₁ : α → ℝ} (hH₁ : Measurable H₁) {A₁ : ℝ}
    (hH₁A : ∀ x, |H₁ x| ≤ A₁) :
    |2 * ∫ ω, replicaPairAverage (μ.tilted (E ω)) F H ∂P +
        ∫ ω, replicaDiff (μ.tilted (E ω)) F H₁ ∂P| ≤
      (4 * (Fintype.card R : ℝ) ^ 2 * A + 2 * Fintype.card R * A₁) * M := by
  obtain ⟨x⟩ : Nonempty α := μ.nonempty_of_neZero
  have hA : 0 ≤ A := (abs_nonneg _).trans (hHA x x)
  have hA₁ : 0 ≤ A₁ := (abs_nonneg _).trans (hH₁A x)
  refine (abs_two_mul_integral_replicaPairAverage_add_le_integral_abs hE hprob hF hFb hH hHA hH₁
    hH₁A).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h (ω : Ω) : ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ≤ M :=
    (le_abs_self _).trans (abs_integral_le_of_forall_abs_le _ fun σ => (abs_abs _).trans_le (hFb σ))
  exact (le_abs_self _).trans (abs_integral_le_of_forall_abs_le _ fun ω =>
    (abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)).trans_le (h ω))

omit [NeZero μ] in
/-- **Eq. (1.376) for a general kernel.** For a symmetric kernel `H`, the cavity derivative
`2 𝔼 replicaPairAverage F H + 𝔼 replicaDiff F H₁` of an observable `F` of `n` replicas is a sum over
all pairs of the `n` replicas and one fresh replica, with `H₁` in place of `H` on the diagonal, plus
`n (n + 1)` times the term of the two fresh replicas. -/
theorem two_mul_integral_replicaPairAverage_add_eq_sum [LinearOrder R] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {F : (R → α) → ℝ} (hF : Measurable F)
    {M : ℝ} (hFb : ∀ σ, |F σ| ≤ M) {H : α → α → ℝ} (hH : Measurable fun p : α × α => H p.1 p.2)
    {A : ℝ} (hHA : ∀ x y, |H x y| ≤ A) (hHs : ∀ x y, H x y = H y x) {H₁ : α → ℝ}
    (hH₁ : Measurable H₁) {A₁ : ℝ} (hH₁A : ∀ x, |H₁ x| ≤ A₁) {T : Option (Option R) →
      Option (Option R) → ℝ} {T₁ : Option (Option R) → ℝ}
    (hT : ∀ i j, T i j = ∫ ω, ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) *
      H (σ i) (σ j) ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P)
    (hT₁ : ∀ i, T₁ i = ∫ ω, ∫ σ : Option (Option R) → α, F (fun a => σ (some (some a))) *
      H₁ (σ i) ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P) :
    2 * ∫ ω, replicaPairAverage (μ.tilted (E ω)) F H ∂P +
        ∫ ω, replicaDiff (μ.tilted (E ω)) F H₁ ∂P =
      ∑ a : R, ∑ b : R, (if a = b then T₁ (some (some a)) else T (some (some a)) (some (some b))) -
        2 * Fintype.card R * ∑ a : R, T (some (some a)) (some none) -
        Fintype.card R * T₁ (some none) +
        Fintype.card R * (Fintype.card R + 1) * T (some none) none := by
  have hm (o : Option R) : Measurable fun σ : Option R → α => F (fun a => σ (some a)) * H₁ (σ o) :=
    (hF.comp (by fun_prop)).mul (hH₁.comp (measurable_pi_apply o))
  have ho (o : Option R) : ∫ ω, ∫ σ : Option R → α, F (fun a => σ (some a)) * H₁ (σ o)
      ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P = T₁ (some o) := by
    rw [hT₁]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact (integral_pi_comp_injective (μ.tilted (E ω)) (Option.some_injective (Option R)) _
      (hm o).aestronglyMeasurable).symm
  have hs := sum_sum_offDiag_eq_two_sum_lt (fun a b : R => T (some (some a)) (some (some b)))
    fun a b => by simp only [hT, hHs]
  have hd : ∑ a : R, ∑ b : R, (if a = b then T₁ (some (some a)) else
      T (some (some a)) (some (some b))) = ∑ a : R, T₁ (some (some a)) +
        ∑ a : R, ∑ b : R, if a = b then 0 else T (some (some a)) (some (some b)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have (b : R) : (if a = b then T₁ (some (some a)) else T (some (some a)) (some (some b))) =
        (if a = b then T₁ (some (some a)) else 0) +
          if a = b then 0 else T (some (some a)) (some (some b)) := by split_ifs <;> simp
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [integral_replicaPairAverage_tilted_eq_combination hE hF hFb (U := fun _ => H)
      (hH.comp measurable_snd) fun _ => hHA,
    integral_replicaDiff_eq fun o => integrable_integral_pi_tilted hE
      ((hm o).comp measurable_snd) fun _ σ => abs_mul_le_mul_of_abs_le (hFb _) (hH₁A (σ o))]
  simp only [replicaPairCombination_eq, id, ho, ← hT, hd, hs]
  ring

/-- **Continuity of the expected replica Gibbs average along an interpolation.** If the coefficients
`sₖ`, `cⱼ` of the energy are continuous then `r ↦ 𝔼 ⟨F⟩_r` is continuous. No differentiability of
the coefficients is needed, so this covers the endpoints of the cavity path, where `√t` and
`√(1 - t)` are not differentiable. -/
theorem continuous_integral_gibbs_replica_path {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : K → α → ℝ} {Xs : Ks → α → ℝ}
    (hX : ∀ k, Measurable (X k)) (hXs : ∀ j, Measurable (Xs j))
    (hXb : ∀ k, ∃ B, ∀ a, |X k a| ≤ B) (hXsb : ∀ j, ∃ B, ∀ a, |Xs j a| ≤ B)
    {F : (R → α) → ℝ} (hF : Measurable F) {M : ℝ} (hFb : ∀ σ, |F σ| ≤ M)
    {Z : K → Ω → ℝ} (hZm : ∀ k, AEMeasurable (Z k) P) {s : K → ℝ → ℝ} {c : Ks → ℝ → ℝ}
    (hs : ∀ k, Continuous (s k)) (hc : ∀ j, Continuous (c j)) {E : ℝ → Ω → α → ℝ}
    (hE : ∀ r ω a, E r ω a = ∑ k, s k r * Z k ω * X k a + ∑ j, c j r * Xs j a) :
    Continuous fun r => ∫ ω, ∫ σ : R → α, F σ ∂(Measure.pi fun _ : R => μ.tilted (E r ω)) ∂P := by
  choose BX hBX using hXb
  choose BXs hBXs using hXsb
  obtain ⟨B, hB⟩ := Finite.exists_le (Sum.elim BX BXs)
  obtain rfl : E = fun r ω a => (0 : ℝ) + ∑ k, s k r * Z k ω * X k a + ∑ j, c j r * Xs j a := by
    funext r ω a
    rw [hE, zero_add]
  have hcont := continuous_integral_tilted_linear (μ := Measure.pi fun _ : R => μ)
    (D := fun _ => ∑ _ : R, 0) (Eb := 0) (B := Fintype.card R * B)
    (X := Sum.elim (fun k σ => ∑ i, X k (σ i)) fun j σ => ∑ i, Xs j (σ i))
    measurable_const
    (Sum.forall.2 ⟨fun k => by simp only [Sum.elim_inl]; fun_prop,
      fun j => by simp only [Sum.elim_inr]; fun_prop⟩) hF
    (fun _ => by rw [Finset.sum_const_zero, abs_zero])
    (Sum.forall.2 ⟨fun k σ => Finset.abs_sum_le_card_mul_of_abs_le _ fun i =>
        (hBX k (σ i)).trans (hB (.inl k)),
      fun j σ => Finset.abs_sum_le_card_mul_of_abs_le _ fun i =>
        (hBXs j (σ i)).trans (hB (.inr j))⟩) hFb
  simp only [pi_tilted_linear_sum_elim (D := fun _ => (0 : ℝ)) (X := X) (Xs := Xs)] at hcont
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  have hz (ω : Ω) : Continuous fun r => Sum.elim (fun k => s k r * Z k ω) fun j => c j r :=
    continuous_pi (Sum.forall.2 ⟨fun k => (hs k).mul continuous_const, hc⟩)
  have hm (r : ℝ) := hcont.measurable.comp_aemeasurable (aemeasurable_cavity_path
    (aemeasurable_pi_iff.2 hZm) (fun k => s k r) fun j => c j r)
  have hcz (ω : Ω) := hcont.comp (hz ω)
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at hm hcz
  exact continuous_of_dominated (bound := fun _ => M) (fun r => (hm r).aestronglyMeasurable)
    (fun r => ae_of_all _ fun ω => norm_integral_le_of_forall_norm_le
      ((abs_nonneg _).trans (hFb fun _ => a₀)) hFb) (integrable_const M) (ae_of_all _ hcz)

end MeasureTheory

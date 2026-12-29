/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.SeparableIsometry
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.CholeskyInfinite
import LeanMachineLearning.ForMathlib.Probability.EmpiricalConvergenceKernel
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramDeFinettiArray
public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.ProductMeasure
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.GramIsometry
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureMeasurable
import LeanMachineLearning.ForMathlib.Probability.EmpiricalConvergence

/-!
# Measurable reconstruction of the Dovbysh–Sudakov measure (Panchenko §1.5, Lemma 1.7)

Let `(h_l, a_l)_{l ≥ 0}` be i.i.d. from a probability measure `η` on `H × ℝ` with `a ≥ 0` almost
surely, `H` a separable Hilbert space, and let `R_{l,l'} = ⟪h_l, h_l'⟫ + δ_{l,l'} a_l`.  Lemma 1.7
says that `η` is, up to an isometry of `H`, a measurable function of the array `R` alone.  The
function is the same for all laws `η`, so `η` may be random: this is the situation of the book,
where the sample is i.i.d. from `η` conditionally on `η`.

The proof has three steps, each formalized here.

1. **The diagonal residual `a₀` is a measurable function of `R`.**  With `g_l = (h_l, √a_l e_l)`,
   `e_l` orthonormal, the squared distance from `g₀` to the span of the other `g_l` is `a₀`: the
   point `h₀` of the support of `η` is approximated by averages of many `h_l` close to it, and
   averaging kills the orthonormal jitter.  We do not construct the vectors `g_l`: the quadratic
   form `‖g₀ - ∑ c_j g_{j+1}‖²` equals `a₀ + ‖h₀ - ∑ c_j h_{j+1}‖² + ∑ c_j² a_{j+1}`, which is
   computed from the entries of `R`, and its infimum over rational weights `c` is `a₀`
   (`iInf_quadForm_eq`).  Exchanging the indices `0` and `l` gives every `a_l`; off the diagonal
   `⟪h_l, h_l'⟫ = R_{l,l'}` and on it `⟪h_l, h_l⟫ = R_{l,l} - a_l`
   (`exists_measurable_gram_recovery`).
2. **Realization.**  The Gram matrix `Γ` of the `h_l` is positive semidefinite, so the rows
   `∑_{k ≤ l} L_{l,k} ε_k` of its Cholesky factor (`Matrix.cholInf`, placed along an orthonormal
   sequence `ε` of the target space `H'`) are measurable functions of `R` with Gram matrix `Γ`.
   After a fixed isometry `J` of `H'` into itself, they are the images of the `h_l` under a linear
   isometry `U : H → H'` (`Orthonormal.exists_linearIsometry_forall_inner_eq`).
3. **Limit.**  The empirical measures of the i.i.d. sample converge weakly to `η` almost surely
   (Varadarajan, `ProbabilityTheory.ae_tendsto_empiricalMeasure`, and for a random measure
   `ProbabilityTheory.ae_compProd_tendsto_empiricalMeasure`), hence those of the reconstructed
   points converge to the image of `η` under the isometry.  The weak limit of empirical measures of
   measurable random points in a Polish space is a measurable function of the points on the
   (measurable) set where it exists (`MeasureTheory.exists_measurable_tendsto_empiricalMeasure`).

## Main declarations

* `ProbabilityTheory.exists_measurable_diag_residual`: `a₀ = A R` almost surely, for a Borel `A`.
* `ProbabilityTheory.exists_measurable_gram_recovery`: the residuals `a_l` and the Gram matrix of
  the `h_l` are Borel functions of `R`.
* `ProbabilityTheory.exists_measurable_dovbysh_reconstruction`: Lemma 1.7 for every fixed law `η`,
  with one reconstruction map for all laws.
* `ProbabilityTheory.exists_measurable_dovbysh_reconstruction_kernel`: Lemma 1.7 for a random
  measure.

* `ProbabilityTheory.not_exists_dovbysh_reconstruction_linearIsometryEquiv`: the isometry in the
  lemma cannot be required to be surjective.

## Deviations from the book

The book's `U` is an orthogonal operator of `H`, that is, a surjective linear isometry.  Here `U` is
a linear isometry of `H` into a given infinite-dimensional separable Hilbert space `H'`; for
`H' = H` it is an isometry of `H` into itself, not necessarily onto.  Surjectivity cannot be
obtained for any choice of the reconstruction map, measurable or not.  Let `S` be a linear isometry
of `H` onto a proper closed subspace, and let the first marginal of `η` be carried by no proper
closed subspace.  The law `η` and its image under `(h, a) ↦ (S h, a)` give arrays with the same law,
so for almost every array `η' R` would be the image of both laws under orthogonal operators.  This
is impossible, since the second law is carried by a proper closed subspace times `ℝ`.
-/

@[expose] public section

open TauCeti.Probability

open MeasureTheory ProbabilityTheory Filter Finset Set TopologicalSpace
open scoped RealInnerProductSpace Topology

namespace ProbabilityTheory

section Diagonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic form `‖g₀ - ∑_j c_j g_{j+1}‖²`, computed from the entries of an array
`R = (⟪g_l, g_l'⟫)`, for rational weights `c` on a finite set `s` of indices (shifted by one). -/
private noncomputable def quadForm (R : ℕ → ℕ → ℝ) (p : Σ s : Finset ℕ, s → ℚ) : ℝ :=
  R 0 0 - 2 * ∑ j : p.1, (p.2 j : ℝ) * R 0 (j + 1) +
    ∑ j : p.1, ∑ k : p.1, (p.2 j : ℝ) * (p.2 k : ℝ) * R (j + 1) (k + 1)

/-- The defining formula of `quadForm`, for rewriting. -/
private theorem quadForm_def (R : ℕ → ℕ → ℝ) (p : Σ s : Finset ℕ, s → ℚ) :
    quadForm R p =
      R 0 0 - 2 * ∑ j : p.1, (p.2 j : ℝ) * R 0 (j + 1) +
      ∑ j : p.1, ∑ k : p.1, (p.2 j : ℝ) * (p.2 k : ℝ) * R (j + 1) (k + 1) := rfl

/-- For the Gram array of the vectors `g_l = (h_l, √(a_l) e_l)` (`e_l` orthonormal), the form
`quadForm` is `a₀ + ‖h₀ - ∑ c_j h_{j+1}‖² + ∑ c_j² a_{j+1}`: the orthonormal jitter contributes
the last term. -/
private lemma quadForm_eq (x : ℕ → H × ℝ) (p : Σ s : Finset ℕ, s → ℚ) :
    quadForm GramArray[x] p =
      (x 0).2 + ‖(x 0).1 - ∑ j : p.1, (p.2 j : ℝ) • (x (j + 1)).1‖ ^ 2 +
        ∑ j : p.1, (p.2 j : ℝ) ^ 2 * (x (j + 1)).2 := by
  obtain ⟨s, c⟩ := p
  have h1 : ‖(x 0).1 - ∑ j : s, (c j : ℝ) • (x (j + 1)).1‖ ^ 2 =
      ⟪(x 0).1, (x 0).1⟫ - 2 * ∑ j : s, (c j : ℝ) * ⟪(x 0).1, (x (j + 1)).1⟫ +
        ∑ j : s, ∑ k : s, (c j : ℝ) * (c k : ℝ) * ⟪(x (j + 1)).1, (x (k + 1)).1⟫ := by
    have hs := norm_sum_smul_sq (univ : Finset s) (fun j => (c j : ℝ)) fun j => (x (j + 1)).1
    rw [norm_sub_sq_real, hs, inner_sum]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hdiag : ∑ j : s, ∑ k : s, (c j : ℝ) * (c k : ℝ) * GramArray[x] (j + 1) (k + 1) =
      ∑ j : s, ∑ k : s, (c j : ℝ) * (c k : ℝ) * ⟪(x (j + 1)).1, (x (k + 1)).1⟫ +
        ∑ j : s, (c j : ℝ) ^ 2 * (x (j + 1)).2 := by
    simp only [mul_add, sum_add_distrib, Nat.add_right_cancel_iff]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp [pow_two, mul_assoc]
  rw [quadForm, h1, hdiag]
  simp only
  simp
  ring

/-- The form of an array with `a ≥ 0` is at least `a₀`. -/
private lemma le_quadForm {x : ℕ → H × ℝ} (hx : ∀ l, 0 ≤ (x l).2) (p : Σ s : Finset ℕ, s → ℚ) :
    (x 0).2 ≤ quadForm GramArray[x] p := by
  rw [quadForm_eq, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _)
    (sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hx _)))

/-- The form at the uniform weights on a set of `m` indices is at most `a₀ + δ² + (a₀ + δ) / m` if
the corresponding terms of the sequence are `δ`-close to `(h₀, a₀)`. -/
private lemma quadForm_average_le {x : ℕ → H × ℝ} {s : Finset ℕ} (hs : s.Nonempty) {δ : ℝ}
    (hδ : ∀ j ∈ s, dist (x (j + 1)) (x 0) ≤ δ) :
    quadForm GramArray[x] ⟨s, fun _ => (#s : ℚ)⁻¹⟩ ≤
      (x 0).2 + δ ^ 2 + ((x 0).2 + δ) / #s := by
  have hm : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have hsum : ∑ _j : s, (#s : ℝ)⁻¹ = 1 := by simp [hm.ne']
  have hvec : (x 0).1 - ∑ j : s, (#s : ℝ)⁻¹ • (x (j + 1)).1 =
      ∑ j : s, (#s : ℝ)⁻¹ • ((x 0).1 - (x (j + 1)).1) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hsum, one_smul]
  have hnorm : ‖(x 0).1 - ∑ j : s, (#s : ℝ)⁻¹ • (x (j + 1)).1‖ ≤ δ := by
    rw [hvec]
    refine norm_sum_smul_le (fun j _ => by positivity) hsum fun j _ => ?_
    rw [← dist_eq_norm, dist_comm]
    exact (le_max_left _ _).trans (hδ j j.property)
  have ha : ∑ j : s, (#s : ℝ)⁻¹ ^ 2 * (x (j + 1)).2 ≤ ((x 0).2 + δ) / #s := by
    calc ∑ j : s, (#s : ℝ)⁻¹ ^ 2 * (x (j + 1)).2
        ≤ ∑ _j : s, (#s : ℝ)⁻¹ ^ 2 * ((x 0).2 + δ) := sum_le_sum fun j _ => by
          have h1 : dist (x (j + 1)).2 (x 0).2 ≤ δ := (le_max_right _ _).trans (hδ j j.property)
          gcongr
          linarith [(abs_le.1 (Real.dist_eq _ _ ▸ h1)).2]
      _ = ((x 0).2 + δ) / #s := by
          rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
          field_simp
  rw [quadForm_eq]
  push_cast
  gcongr

/-- A sequence with cluster point `p` has, for every `m`, a set of `m` positive indices whose terms
are within distance `δ` of `p`. -/
private lemma exists_finset_card_eq_forall_dist_le {E : Type*} [PseudoMetricSpace E] {x : ℕ → E}
    {p : E} (hx : MapClusterPt p atTop x) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ s : Finset ℕ, #s = m ∧ ∀ j ∈ s, dist (x (j + 1)) p ≤ δ := by
  have hfreq := mapClusterPt_iff_frequently.1 hx _ (Metric.closedBall_mem_nhds p hδ)
  rw [← map_add_atTop_eq_nat 1, frequently_map, Nat.frequently_atTop_iff_infinite] at hfreq
  obtain ⟨s, hs, hcard⟩ := hfreq.exists_subset_card_eq m
  exact ⟨s, hcard, fun j hj => hs hj⟩

/-- **The diagonal residual is a rational infimum.**  If `x₀ = (h₀, a₀)` is a cluster point of the
sequence `x_l = (h_l, a_l)` (and `a ≥ 0`), then `a₀` is the infimum of `quadForm R` over rational
weights, where `R` is the Gram array of the `h_l` with `a_l` added on the diagonal.  Indeed
`quadForm` is `a₀ + ‖h₀ - ∑ c_j h_{j+1}‖² + ∑ c_j² a_{j+1}` (`quadForm_eq`) and the average of `m`
terms close to `(h₀, a₀)` makes the last two terms small. -/
private lemma iInf_quadForm_eq {x : ℕ → H × ℝ} (hx : ∀ l, 0 ≤ (x l).2)
    (hclu : MapClusterPt (x 0) atTop x) :
    ⨅ p : (Σ s : Finset ℕ, s → ℚ), quadForm GramArray[x] p = (x 0).2 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_ciInf (le_quadForm hx))
  set δ : ℝ := min 1 (ε / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ((x 0).2 + 1) / ε)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by have := hx 0; positivity) hm
  obtain ⟨s, rfl, hs⟩ := exists_finset_card_eq_forall_dist_le hclu hδ0 m
  calc ⨅ p, quadForm GramArray[x] p ≤ (x 0).2 + δ ^ 2 + ((x 0).2 + δ) / #s :=
        (ciInf_le ⟨_, forall_mem_range.2 (le_quadForm hx)⟩ _).trans
          (quadForm_average_le (card_pos.1 (by exact_mod_cast hm0)) hs)
    _ ≤ (x 0).2 + ε / 2 + ε / 2 := by
        have h1 : δ ≤ 1 := min_le_left _ _
        have h2 : ((x 0).2 + δ) / #s ≤ ε / 2 := by
          rw [div_lt_iff₀ hε] at hm
          rw [div_le_iff₀ hm0]
          linarith
        have h3 : δ ^ 2 ≤ ε / 2 := (pow_le_of_le_one hδ0.le h1 two_ne_zero).trans (min_le_right _ _)
        gcongr
    _ = (x 0).2 + ε := by ring

/-- A rational quadratic form in the entries of an array is measurable in the array. -/
private lemma measurable_quadForm (p : Σ s : Finset ℕ, s → ℚ) :
    Measurable fun R : ℕ → ℕ → ℝ => quadForm R p := by
  simp only [quadForm_def]
  fun_prop

end Diagonal

section Sample

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]

/-- **The diagonal residual `a₀` is a measurable function of the array.**  There is a Borel function
`A` of an array such that, for every law `η` on `H × ℝ` with `a ≥ 0` and an i.i.d. sample
`(h_l, a_l)_l` from `η`, `a₀ = A R` almost surely, where `R_{l,l'} = ⟪h_l, h_l'⟫ + δ_{l,l'} a_l`.
The function `A` is the infimum over rational weights of the quadratic form `‖g₀ - ∑ c_j g_{j+1}‖²`
computed from the entries of `R` (`iInf_quadForm_eq`); it does not depend on `η`.  The almost sure
input is that `(h₀, a₀)` lies in the support of `η`, hence is a cluster point of the sample
(`ProbabilityTheory.ae_forall_mapClusterPt_of_mem_support`). -/
theorem exists_measurable_diag_residual :
    ∃ A : (ℕ → ℕ → ℝ) → ℝ, Measurable A ∧
      ∀ (η : Measure (H × ℝ)) [IsProbabilityMeasure η], (∀ᵐ q ∂η, 0 ≤ q.2) →
        ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => η), A GramArray[x] = (x 0).2 := by
  refine ⟨fun R => ⨅ p : (Σ s : Finset ℕ, s → ℚ), quadForm R p,
    Measurable.iInf measurable_quadForm, fun η _ hη => ?_⟩
  have hev := fun l : ℕ => measurePreserving_eval_infinitePi (fun _ : ℕ => η) l
  filter_upwards [ae_forall_mapClusterPt_of_mem_support η,
    (hev 0).quasiMeasurePreserving.ae (Measure.support_mem_ae (μ := η)),
    ae_all_iff.2 fun l => (hev l).quasiMeasurePreserving.ae hη] with x hclu hsupp hnn
  exact iInf_quadForm_eq hnn (hclu _ hsupp)

/-- **The diagonal residuals `a_l` and the Gram matrix of the `h_l` are measurable functions of
the array.**  There are Borel functions `a' l` and `Γ · l l'` of an array such that, for every law
`η` on `H × ℝ` with `a ≥ 0`, an i.i.d. sample `(h_l, a_l)_l` from `η` and its array `R`, almost
surely `a' l R = a_l` and `Γ R l l' = ⟪h_l, h_l'⟫` for all `l, l'`.  Here `a' l` applies the
function `A` of `exists_measurable_diag_residual` to the array with the indices `0` and `l`
exchanged (the law of the sample is invariant under this exchange), and off the diagonal
`⟪h_l, h_l'⟫ = R l l'` while on the diagonal `⟪h_l, h_l⟫ = R l l - a_l`. -/
theorem exists_measurable_gram_recovery :
    ∃ (a' : ℕ → (ℕ → ℕ → ℝ) → ℝ) (Γ : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ),
      (∀ l, Measurable (a' l)) ∧ (∀ l l', Measurable fun R => Γ R l l') ∧
      ∀ (η : Measure (H × ℝ)) [IsProbabilityMeasure η], (∀ᵐ q ∂η, 0 ≤ q.2) →
        ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => η), ∀ l l',
          a' l GramArray[x] = (x l).2 ∧ Γ GramArray[x] l l' = ⟪(x l).1, (x l').1⟫ := by
  obtain ⟨A, hA, hAe⟩ := exists_measurable_diag_residual H
  set a' : ℕ → (ℕ → ℕ → ℝ) → ℝ := fun l R =>
    A fun i j => R (Equiv.swap 0 l i) (Equiv.swap 0 l j) with ha'
  have ha'm : ∀ l, Measurable (a' l) := fun l => hA.comp (by fun_prop)
  refine ⟨a', fun R l l' => R l l' - if l = l' then a' l R else 0, ha'm, fun l l' => ?_,
    fun η _ hη => ?_⟩
  · by_cases h : l = l' <;> simp only [h, ite_true, ite_false] <;> fun_prop
  · have hall : ∀ l : ℕ, ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => η),
        a' l GramArray[x] = (x l).2 := fun l => by
      filter_upwards [(TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => η)
        (Equiv.swap 0 l).injective).quasiMeasurePreserving.ae (hAe η hη)] with x hx
      simpa [ha'] using hx
    filter_upwards [ae_all_iff.2 hall] with x hx l l'
    exact ⟨hx l, by rw [hx l]; exact add_sub_cancel_right _ _⟩

end Sample

section Reconstruction

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] [SeparableSpace H'] [MeasurableSpace H']
  [BorelSpace H']

/-- **Reconstruction of a law from one sequence.**  Let `a' l` and `Γ · l l'` be measurable
functions of an array.  There is a measurable map `η'` from arrays to probability measures on
`H' × ℝ` with the following property.  Let `x l = (h l, a l)` be a sequence whose empirical measures
converge weakly to `η` and from whose array `R` the functions `a'` and `Γ` recover the `a l` and the
Gram matrix of the `h l`.  Then `η' R` is the image of `η` under `(h, a) ↦ (U h, a)` for a linear
isometry `U`. -/
private lemma exists_measurable_reconstruction_of_tendsto {ε : ℕ → H'} (hε : Orthonormal ℝ ε)
    {a' : ℕ → (ℕ → ℕ → ℝ) → ℝ} {Γ : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ} (ha' : ∀ l, Measurable (a' l))
    (hΓ : ∀ l l', Measurable fun R => Γ R l l') :
    ∃ η' : (ℕ → ℕ → ℝ) → ProbabilityMeasure (H' × ℝ), Measurable η' ∧
      ∀ (η : Measure (H × ℝ)) [IsProbabilityMeasure η] (x : ℕ → H × ℝ),
        (∀ l l', a' l GramArray[x] = (x l).2 ∧ Γ GramArray[x] l l' = ⟪(x l).1, (x l').1⟫) →
        Tendsto (TauCeti.Probability.empiricalMeasure x) atTop (𝓝 η.toProbabilityMeasure) →
        ∃ U : H →ₗᵢ[ℝ] H', (η' GramArray[x] : Measure (H' × ℝ)) = η.map fun q => (U q.1, q.2) := by
  obtain ⟨J, hJ⟩ := hε.exists_linearIsometry_forall_inner_eq (ι := ℕ) (E := H)
  set y : ℕ → (ℕ → ℕ → ℝ) → H' × ℝ := fun l R =>
    (J (∑ k ∈ range (l + 1), Matrix.cholInf (Γ R) l k • ε k), a' l R) with hy
  have hΓm : Measurable Γ := measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' => hΓ l l'
  have hym : ∀ l, Measurable (y l) := fun l =>
    (J.continuous.measurable.comp (Finset.measurable_sum _ fun k _ =>
      ((Matrix.measurable_cholInf l k).comp hΓm).smul_const _)).prodMk (ha' l)
  obtain ⟨-, g, hgm, hg⟩ := exists_measurable_tendsto_empiricalMeasure hym
  refine ⟨g, hgm, fun η _ x hx hconv => ?_⟩
  have hpsd : ∀ k : ℕ, (Matrix.of fun l l' : Fin k => Γ GramArray[x] l l').PosSemidef := fun k => by
    simp only [(hx _ _).2]
    exact Matrix.posSemidef_gram ℝ fun l : Fin k => (x l).1
  obtain ⟨U, hU⟩ := hJ (fun l => (x l).1) _ fun l l' =>
    (Matrix.inner_cholInf_realization ε hε hpsd l l').trans (hx l l').2
  refine ⟨U, ?_⟩
  set f : H × ℝ → H' × ℝ := fun q => (U q.1, q.2) with hf
  have hfc : Continuous f := by fun_prop
  -- the empirical measures of the reconstructed points are the images of those of the sample
  have hT : ∀ n : ℕ, TauCeti.Probability.empiricalMeasure (fun i => y i GramArray[x]) n
      = (TauCeti.Probability.empiricalMeasure x n).map f := fun n => by
    rw [TauCeti.Probability.empiricalMeasure_eq_empiricalMeasureOfFintype,
      TauCeti.Probability.empiricalMeasure_eq_empiricalMeasureOfFintype,
      map_empiricalMeasureOfFintype hfc.measurable]
    exact congrArg empiricalMeasureOfFintype <| funext fun i => Prod.ext (hU i).symm (hx i 0).1
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hconv hfc
  simp only [← hT] at hlim
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (hg _ ⟨_, hlim⟩) hlim)

/-- **Lemma 1.7 (Panchenko §1.5), measurable reconstruction of the Dovbysh–Sudakov measure.**
Let `H` be a separable Hilbert space and `H'` a separable Hilbert space that contains an infinite
orthonormal sequence (for example `H' = H` if `H` has infinite dimension).  There is *one*
measurable map `η'` from arrays to probability measures on `H' × ℝ` such that the following holds
for every law `η` on `H × ℝ` with `a ≥ 0` almost surely.  If `(h_l, a_l)_l` are i.i.d. from `η` and
`R_{l,l'} = ⟪h_l, h_l'⟫ + δ_{l,l'} a_l`, then almost surely `η' R` is the image of `η` under
`(h, a) ↦ (U h, a)` for a linear isometry `U : H → H'` depending on the sample.  Thus `η` is
recovered, up to an isometry, as a measurable function of the array `R` alone.

The reconstructed vectors are the images, under a fixed isometry `J` of `H'` into itself, of the
rows `∑_{k ≤ l} L_{l,k} ε_k` of the Cholesky factor of the Gram matrix of the `h_l`, which is a
measurable function of `R` (`exists_measurable_gram_recovery`).  Without `J` the isometry `U` need
not exist: the rows may span `H'` although the `h_l` do not span `H`. -/
theorem exists_measurable_dovbysh_reconstruction {ε : ℕ → H'} (hε : Orthonormal ℝ ε) :
    ∃ η' : (ℕ → ℕ → ℝ) → ProbabilityMeasure (H' × ℝ), Measurable η' ∧
      ∀ (η : Measure (H × ℝ)) [IsProbabilityMeasure η], (∀ᵐ q ∂η, 0 ≤ q.2) →
        ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => η), ∃ U : H →ₗᵢ[ℝ] H',
          (η' GramArray[x] : Measure (H' × ℝ)) = η.map fun q => (U q.1, q.2) := by
  obtain ⟨a', Γ, ha', hΓ, hrec⟩ := exists_measurable_gram_recovery H
  obtain ⟨η', hη'm, hη'⟩ := exists_measurable_reconstruction_of_tendsto (H := H) hε ha' hΓ
  refine ⟨η', hη'm, fun η _ hη => ?_⟩
  filter_upwards [hrec η hη, ae_tendsto_empiricalMeasure η] with x hx hconv
  exact hη' η x hx hconv

/-- **Lemma 1.7 (Panchenko §1.5) for a random measure.**  Let `H` and `H'` be as in
`exists_measurable_dovbysh_reconstruction`.  There is one measurable map `η'` from arrays to
probability measures on `H' × ℝ` with the following property.  Let `η` be a random probability
measure on `H × ℝ`, that is, a Markov kernel `ω ↦ η ω` on a measure space `(Ω, P)`, with `a ≥ 0`
almost surely.  Let `(h_l, a_l)_l` be i.i.d. from `η ω` conditionally on `ω`: the pair of `ω` and
the sample has the law `P ⊗ₘ K` with `K ω = (η ω)^{⊗ ℕ}`.  Then almost surely `η' R` is the image of
`η ω` under `(h, a) ↦ (U h, a)` for a linear isometry `U : H → H'` depending on the sample and on
`ω`, where `R_{l,l'} = ⟪h_l, h_l'⟫ + δ_{l,l'} a_l`. -/
theorem exists_measurable_dovbysh_reconstruction_kernel {ε : ℕ → H'} (hε : Orthonormal ℝ ε) :
    ∃ η' : (ℕ → ℕ → ℝ) → ProbabilityMeasure (H' × ℝ), Measurable η' ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (η : Kernel Ω (H × ℝ)) [IsMarkovKernel η]
        (K : Kernel Ω (ℕ → H × ℝ)), (∀ ω, K ω = Measure.infinitePi fun _ => η ω) →
        (∀ᵐ ω ∂P, ∀ᵐ q ∂η ω, 0 ≤ q.2) →
        ∀ᵐ p ∂(P ⊗ₘ K), ∃ U : H →ₗᵢ[ℝ] H',
          (η' GramArray[p.2] : Measure (H' × ℝ)) = (η p.1).map fun q => (U q.1, q.2) := by
  obtain ⟨a', Γ, ha', hΓ, hrec⟩ := exists_measurable_gram_recovery H
  obtain ⟨η', hη'm, hη'⟩ := exists_measurable_reconstruction_of_tendsto (H := H) hε ha' hΓ
  refine ⟨η', hη'm, fun {Ω} _ P η _ K hK hη => ?_⟩
  have hR : Measurable fun p : Ω × (ℕ → H × ℝ) => GramArray[p.2] :=
    measurable_gramArray.comp measurable_snd
  have hgram : ∀ᵐ p ∂(P ⊗ₘ K), ∀ l l', a' l GramArray[p.2] = (p.2 l).2 ∧
      Γ GramArray[p.2] l l' = ⟪(p.2 l).1, (p.2 l').1⟫ := by
    refine Measure.ae_compProd_of_ae_ae ?_ (hη.mono fun ω hω => by rw [hK]; exact hrec _ hω)
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun l' =>
      (measurableSet_eq_fun ((ha' l).comp hR) (by fun_prop)).inter
        (measurableSet_eq_fun ((hΓ l l').comp hR) (by fun_prop))
  filter_upwards [hgram, ae_compProd_tendsto_empiricalMeasure P η hK] with p hp hconv
  exact hη' (η p.1) p.2 hp hconv

end Reconstruction

section NotSurjective

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

omit [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] in
/-- The shift of a Hilbert basis: a linear isometry of `H` with `S (b n) = b (n + 1)`. -/
private lemma exists_linearIsometry_shift (b : HilbertBasis ℕ ℝ H) :
    ∃ S : H →ₗᵢ[ℝ] H, ∀ n, S (b n) = b (n + 1) := by
  have hv := (b.orthonormal.comp _ (add_left_injective 1)).orthogonalFamily
  refine ⟨hv.linearIsometry.comp b.repr.toLinearIsometry, fun n => ?_⟩
  simp [HilbertBasis.repr_self]

/-- If the images of a law `η` under `(h, a) ↦ (U h, a)` and `(h, a) ↦ (V h, a)` agree, then a
vector which is orthogonal to `V h` for almost every `h` is orthogonal to `U h` for almost every
`h`. -/
private lemma ae_inner_eq_zero_of_map_eq {η : Measure (H × ℝ)} {U V : H → H} (hU : Continuous U)
    (hV : Continuous V) (h : η.map (fun q => (U q.1, q.2)) = η.map fun q => (V q.1, q.2)) {z : H}
    (hz : ∀ᵐ q ∂η, ⟪z, V q.1⟫ = 0) : ∀ᵐ q ∂η, ⟪z, U q.1⟫ = 0 := by
  have hm : MeasurableSet {q : H × ℝ | ⟪z, q.1⟫ = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hid : IdentDistrib (fun q : H × ℝ => (V q.1, q.2)) (fun q => (U q.1, q.2)) η η :=
    ⟨Continuous.aemeasurable (by fun_prop), Continuous.aemeasurable (by fun_prop), h.symm⟩
  exact hid.ae_snd (p := fun q => ⟪z, q.1⟫ = 0) hm hz

/-- **The isometry in Lemma 1.7 cannot be chosen surjective.**  In a Hilbert space with a countably
infinite Hilbert basis there is no map `η'` (measurable or not) from arrays to measures such that,
for every law `η` with `a ≥ 0`, the measure `η' R` is almost surely the image of `η` under
`(h, a) ↦ (U h, a)` for a *surjective* linear isometry `U` of `H`, that is, for an orthogonal
operator.  Let `η` be a law on the points `(b n, 0)` which charges all of them, and let `S` be the
shift `S (b n) = b (n + 1)`.  Then `η` and its image under `(h, a) ↦ (S h, a)` give arrays with the
same law, but the first one is carried by no proper closed subspace and the second one is carried by
the orthogonal complement of `b 0`. -/
theorem not_exists_dovbysh_reconstruction_linearIsometryEquiv (b : HilbertBasis ℕ ℝ H) :
    ¬ ∃ η' : (ℕ → ℕ → ℝ) → Measure (H × ℝ),
      ∀ (η : Measure (H × ℝ)) [IsProbabilityMeasure η], (∀ᵐ q ∂η, 0 ≤ q.2) →
        ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => η), ∃ U : H ≃ₗᵢ[ℝ] H,
          η' GramArray[x] = η.map fun q => (U q.1, q.2) := by
  rintro ⟨η', hη'⟩
  obtain ⟨S, hS⟩ := exists_linearIsometry_shift b
  have hSm : Measurable fun q : H × ℝ => (S q.1, q.2) := by fun_prop
  set η : Measure (H × ℝ) := (poissonMeasure 1).map fun n => (b n, 0) with hη
  have hae : ∀ {p : H × ℝ → Prop}, MeasurableSet {q | p q} →
      ((∀ᵐ q ∂η, p q) ↔ ∀ n, p (b n, 0)) := by
    intro p hp
    rw [hη, ae_map_iff (by fun_prop) hp, ae_iff_of_countable]
    refine forall_congr' fun n => ⟨fun h => h ?_, fun h _ => h⟩
    simp only [poissonMeasure_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hpos : ∀ᵐ q ∂η, 0 ≤ q.2 :=
    (hae (measurableSet_le measurable_const measurable_snd)).2 fun _ => le_rfl
  have h1 := hη' η hpos
  have h2 := hη' (η.map fun q => (S q.1, q.2))
    ((ae_map_iff hSm.aemeasurable (measurableSet_le measurable_const measurable_snd)).2 hpos)
  rw [← Measure.infinitePi_map_pi (μ := fun _ : ℕ => η) fun _ => hSm] at h2
  obtain ⟨x, ⟨U, hU⟩, V, hV⟩ := (h1.and (ae_of_ae_map (by fun_prop) h2)).exists
  simp only [S.inner_map_map] at hV
  rw [hU, Measure.map_map (by fun_prop) hSm] at hV
  have horth := ae_inner_eq_zero_of_map_eq (V := V ∘ S) (z := V (b 0)) U.continuous
    (V.continuous.comp S.continuous) hV
    ((hae (measurableSet_eq_fun (by fun_prop) measurable_const)).2 fun n => by
      simpa [hS] using b.orthonormal.2 n.succ_ne_zero.symm)
  have h0 : ∀ n, ⟪V (b 0), U (b n)⟫ = 0 :=
    (hae (measurableSet_eq_fun (by fun_prop) measurable_const)).1 horth
  have hz : U.symm (V (b 0)) = 0 := by
    refine b.repr.map_eq_zero_iff.1 (lp.ext (funext fun n => ?_))
    rw [b.repr_apply_apply, real_inner_comm, ← U.inner_map_map, U.apply_symm_apply]
    exact h0 n
  exact b.orthonormal.ne_zero 0 (by simpa using hz)

end NotSurjective

end ProbabilityTheory

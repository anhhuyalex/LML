/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Order.FiniteCommonBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenRectGaussian
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenRectComparison
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.GibbsMoments.SKOverlapCLTGibbsPolynomials
public import LeanMachineLearning.Optimization.Renormalization.PairingWick
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIteratedDeriv
import LeanMachineLearning.ForMathlib.Data.Fintype.DisjointTransversal
import LeanMachineLearning.ForMathlib.Probability.Moments.FiniteRecurrence
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIterBound
import Mathlib.CategoryTheory.Category.Basic
public import
  LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.GibbsMoments.SKOverlapCLTGibbsPolynomials

/-!
# The Gaussian leading term of a product of two pairings of full rectangles

Step E3d of Proposition 1.11.10 (Talagrand, Eq. (1.345)-(1.346)): the coupled mean of
`∏_{P₀} U ∏_P U`, with `U` the full rectangle on `N + 1` sites of the replica pairs `pairMap`,
is `(4 A²/(N+1))^m` if `P = P₀` and `0` otherwise, up to `O((N+1)^{-(2m+1)/2})`.
The pair `T` variables of the rectangles are Gaussian (`sk_T_lincomb_gibbs_moments_uniform`),
and the Gaussian computation is the spin-free `integral_pi_gaussian_rect_pairing_sq`,
`integral_pi_gaussian_rect_pairings_of_ne`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix
namespace SpinGlasses

/-- The signed sum over the four choices of one replica in each difference of the centered pair
overlap `T` (replicas ordered by `min`/`max`) is the full rectangle: the centering `b` cancels,
because each difference of replicas is centered. -/
theorem sum_centered_pair_overlap_eq_rect (N n : ℕ) (ρ : Fin n → Fin (N + 1) → ℤˣ)
    (b : Fin (N + 1) → ℝ)
    (x₁ x₂ y₁ y₂ : Fin n) :
    ∑ e : Bool × Bool, ((if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)) *
      ((N + 1 : ℝ)⁻¹ * ∑ i : Fin (N + 1),
        ((ρ (min (if e.1 then x₂ else x₁) (if e.2 then y₂ else y₁)) i : ℝ) - b i) *
        ((ρ (max (if e.1 then x₂ else x₁) (if e.2 then y₂ else y₁)) i : ℝ) - b i)) =
      (N + 1 : ℝ)⁻¹ * (∑ i : Fin (N + 1), (ρ x₁ i : ℝ) * (ρ y₁ i : ℝ)) -
      (N + 1 : ℝ)⁻¹ * (∑ i : Fin (N + 1), (ρ x₂ i : ℝ) * (ρ y₁ i : ℝ)) -
      (N + 1 : ℝ)⁻¹ * (∑ i : Fin (N + 1), (ρ x₁ i : ℝ) * (ρ y₂ i : ℝ)) +
      (N + 1 : ℝ)⁻¹ * (∑ i : Fin (N + 1), (ρ x₂ i : ℝ) * (ρ y₂ i : ℝ)) := by
  have hsymm (p q : Fin n) : ∑ i : Fin (N + 1),
      ((ρ (min p q) i : ℝ) - b i) * ((ρ (max p q) i : ℝ) - b i) =
      ∑ i : Fin (N + 1), ((ρ p i : ℝ) - b i) * ((ρ q i : ℝ) - b i) := by
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsum : (∑ i : Fin (N + 1), ((ρ x₁ i : ℝ) - b i) * ((ρ y₁ i : ℝ) - b i)) -
      (∑ i : Fin (N + 1), ((ρ x₂ i : ℝ) - b i) * ((ρ y₁ i : ℝ) - b i)) -
      (∑ i : Fin (N + 1), ((ρ x₁ i : ℝ) - b i) * ((ρ y₂ i : ℝ) - b i)) +
      (∑ i : Fin (N + 1), ((ρ x₂ i : ℝ) - b i) * ((ρ y₂ i : ℝ) - b i)) =
      (∑ i : Fin (N + 1), (ρ x₁ i : ℝ) * (ρ y₁ i : ℝ)) -
      (∑ i : Fin (N + 1), (ρ x₂ i : ℝ) * (ρ y₁ i : ℝ)) -
      (∑ i : Fin (N + 1), (ρ x₁ i : ℝ) * (ρ y₂ i : ℝ)) +
      (∑ i : Fin (N + 1), (ρ x₂ i : ℝ) * (ρ y₂ i : ℝ)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hsymm, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_false,
    ite_true]
  linear_combination ((N + 1 : ℝ)⁻¹) * hsum

/-- **Eq. (1.345)-(1.346), one fixed configuration.** For fixed pairings `P₀`, `P` and fixed
replica pairs, the coupled mean of the product of the full rectangles is the Gaussian reference
times `(N+1)^{-m}`, up to `O((N+1)^{-(2m+1)/2})`. The constant may depend on the configuration;
`sk_hanen_full_pairings_gaussian` makes it uniform by taking a maximum over the finitely many
configurations. -/
theorem sk_hanen_full_pairings_gaussian_data {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ)
    (P₀ P : Finpartition.Pairing (univ : Finset (Fin (2 * m))))
    (pairMap : Fin (2 * m) → Fin n × Fin n) (hxy : ∀ v, (pairMap v).1 ≠ (pairMap v).2)
    (hdisj : ∀ u v : Fin (2 * m), u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * √q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
      ∀ (N : ℕ),
      |skCavityPathMean N n β q h 1 (fun σ =>
          P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
              skRectOverlap% N σ (pairMap u).1 (pairMap u).2 (pairMap v).1 (pairMap v).2) *
            P.val.blockProduct (Renormalization.pairWeight fun u v =>
              skRectOverlap% N σ (pairMap u).1 (pairMap u).2 (pairMap v).1 (pairMap v).2)) -
        ((N : ℝ) + 1) ⁻¹ ^ m *
          ∫ z : (Fin n × Fin n) ⊕ Fin n → ℝ,
            P₀.val.blockProduct (Renormalization.pairWeight fun a b => ∑ e : Bool × Bool,
              ((if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)) *
                (√(skPairLimitVariance β q qhat) * z (Sum.inl
                  (min (if e.1 then (pairMap a).2 else (pairMap a).1)
                    (if e.2 then (pairMap b).2 else (pairMap b).1),
                   max (if e.1 then (pairMap a).2 else (pairMap a).1)
                    (if e.2 then (pairMap b).2 else (pairMap b).1))))) *
            P.val.blockProduct (Renormalization.pairWeight fun a b => ∑ e : Bool × Bool,
              ((if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)) *
                (√(skPairLimitVariance β q qhat) * z (Sum.inl
                  (min (if e.1 then (pairMap a).2 else (pairMap a).1)
                    (if e.2 then (pairMap b).2 else (pairMap b).1),
                   max (if e.1 then (pairMap a).2 else (pairMap a).1)
                    (if e.2 then (pairMap b).2 else (pairMap b).1)))))
            ∂(Measure.pi fun _ : (Fin n × Fin n) ⊕ Fin n => gaussianReal 0 1)| ≤
        C / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨u, v, huv, hlab⟩ :=
    Renormalization.exists_labels_prod_pairWeight_mul (m := m) P₀ P (by simp)
  let rep : Fin (2 * m) → Bool → Fin n := fun w e => if e then (pairMap w).2 else (pairMap w).1
  have hne (j : Fin (m + m)) (e : Bool × Bool) : rep (u j) e.1 ≠ rep (v j) e.2 := by
    intro h
    exact huv j (eq_and_eq_of_ite_endpoint_eq pairMap hxy hdisj h).1
  have ho : ∀ (j : Fin (m + m)) (e : Bool × Bool), (fun _ _ => true) j e = true →
      min (rep (u j) e.1) (rep (v j) e.2) < max (rep (u j) e.1) (rep (v j) e.2) :=
    fun j e _ => min_lt_max.2 (hne j e)
  obtain ⟨C, hCpos, hCs⟩ := sk_T_lincomb_gibbs_moments_uniform hΘ
    (K := Fin (m + m)) (M := Bool × Bool) (fun _ _ => true)
    (fun j e => min (rep (u j) e.1) (rep (v j) e.2))
    (fun j e => max (rep (u j) e.1) (rep (v j) e.2))
    (fun _ e => (if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)) ho
  refine ⟨C, hCpos, fun β h q qhat hx hqhat N => ?_⟩
  obtain ⟨-, hdev, -⟩ := hCs β h q qhat hx hqhat N _ rfl _
    (fun _ _ => rfl) _ (fun _ => rfl) _ rfl _ rfl
  have hexp : (Fintype.card (Fin (m + m)) : ℝ) / 2 = m := by
    rw [Fintype.card_fin]; push_cast; ring
  have hexp' : ((2 * m + 1 : ℕ) : ℝ) / 2 = m + 1 / 2 := by push_cast; ring
  rw [hexp] at hdev
  have hscale (X Z : ℝ) (h : |((N : ℝ) + 1) ^ (m : ℝ) * X - Z| ≤ C / √((N : ℝ) + 1)) :
      |X - ((N : ℝ) + 1)⁻¹ ^ m * Z| ≤ C / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
    rw [hexp', inv_pow, inv_mul_eq_div, ← Real.rpow_natCast _ m]
    exact (abs_normalized_moment_sub_le_iff (by positivity)).1 h
  refine hscale _ _ ?_
  rw [skCavityPathMean_one, ← integral_const_mul]
  obtain ⟨V, hVs, -, -, hVz⟩ :=
    exists_rect_pairWeight_coeff pairMap hxy hdisj (√(skPairLimitVariance β q qhat))
  convert hdev using 4
  · funext g
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
    dsimp only
    rw [← hlab _ fun a b => rect_overlap_comm ρ _ (pairMap a) (pairMap b)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [ite_true]
    exact (sum_centered_pair_overlap_eq_rect N n ρ _ _ _ _ _).symm
  · funext z
    rw [← hlab _ fun a b => (hVz a b z).symm.trans
      ((congrArg (fun V' => V' ⬝ᵥ z) (hVs a b)).trans (hVz b a z))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [ite_true]
    rfl

/-- **Eq. (1.345)-(1.346), uniform in the configuration.** The constant depends on `m`, `n`
and `Θ` only: it is the maximum of the finitely many constants of
`sk_hanen_full_pairings_gaussian_data`. -/
theorem sk_hanen_full_pairings_gaussian {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * √q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
      ∀ (N : ℕ)
      (P₀ P : Finpartition.Pairing (univ : Finset (Fin (2 * m))))
      (pairMap : Fin (2 * m) → Fin n × Fin n), (∀ v, (pairMap v).1 ≠ (pairMap v).2) →
      (∀ u v : Fin (2 * m), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
              skRectOverlap% N σ (pairMap u).1 (pairMap u).2 (pairMap v).1 (pairMap v).2) *
            P.val.blockProduct (Renormalization.pairWeight fun u v =>
              skRectOverlap% N σ (pairMap u).1 (pairMap u).2 (pairMap v).1 (pairMap v).2)) -
        ((N : ℝ) + 1) ⁻¹ ^ m *
          ∫ z : (Fin n × Fin n) ⊕ Fin n → ℝ,
            P₀.val.blockProduct (Renormalization.pairWeight fun a b => ∑ e : Bool × Bool,
              ((if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)) *
                (√(skPairLimitVariance β q qhat) * z (Sum.inl
                  (min (if e.1 then (pairMap a).2 else (pairMap a).1)
                    (if e.2 then (pairMap b).2 else (pairMap b).1),
                   max (if e.1 then (pairMap a).2 else (pairMap a).1)
                    (if e.2 then (pairMap b).2 else (pairMap b).1))))) *
            P.val.blockProduct (Renormalization.pairWeight fun a b => ∑ e : Bool × Bool,
              ((if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)) *
                (√(skPairLimitVariance β q qhat) * z (Sum.inl
                  (min (if e.1 then (pairMap a).2 else (pairMap a).1)
                    (if e.2 then (pairMap b).2 else (pairMap b).1),
                   max (if e.1 then (pairMap a).2 else (pairMap a).1)
                    (if e.2 then (pairMap b).2 else (pairMap b).1)))))
            ∂(Measure.pi fun _ : (Fin n × Fin n) ⊕ Fin n => gaussianReal 0 1)| ≤
        K / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  let Q : Finpartition.Pairing (univ : Finset (Fin (2 * m))) ×
      Finpartition.Pairing (univ : Finset (Fin (2 * m))) × (Fin (2 * m) → Fin n × Fin n) →
      ℝ → Prop := fun x C =>
    (∀ v, (x.2.2 v).1 ≠ (x.2.2 v).2) →
    (∀ u v : Fin (2 * m), u ≠ v →
      (x.2.2 u).1 ≠ (x.2.2 v).1 ∧ (x.2.2 u).1 ≠ (x.2.2 v).2 ∧
      (x.2.2 u).2 ≠ (x.2.2 v).1 ∧ (x.2.2 u).2 ≠ (x.2.2 v).2) →
    ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
    ∫ t : ℝ, Real.tanh (β * t * √q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
    ∀ (N : ℕ),
    |skCavityPathMean N n β q h 1 (fun σ =>
        x.1.val.blockProduct (Renormalization.pairWeight fun u v =>
            skRectOverlap% N σ (x.2.2 u).1 (x.2.2 u).2 (x.2.2 v).1 (x.2.2 v).2) *
          x.2.1.val.blockProduct (Renormalization.pairWeight fun u v =>
            skRectOverlap% N σ (x.2.2 u).1 (x.2.2 u).2 (x.2.2 v).1 (x.2.2 v).2)) -
      ((N : ℝ) + 1) ⁻¹ ^ m *
        ∫ z : (Fin n × Fin n) ⊕ Fin n → ℝ,
          x.1.val.blockProduct (Renormalization.pairWeight fun a b => ∑ e : Bool × Bool,
            ((if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)) *
              (√(skPairLimitVariance β q qhat) * z (Sum.inl
                (min (if e.1 then (x.2.2 a).2 else (x.2.2 a).1)
                  (if e.2 then (x.2.2 b).2 else (x.2.2 b).1),
                 max (if e.1 then (x.2.2 a).2 else (x.2.2 a).1)
                  (if e.2 then (x.2.2 b).2 else (x.2.2 b).1))))) *
          x.2.1.val.blockProduct (Renormalization.pairWeight fun a b => ∑ e : Bool × Bool,
            ((if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)) *
              (√(skPairLimitVariance β q qhat) * z (Sum.inl
                (min (if e.1 then (x.2.2 a).2 else (x.2.2 a).1)
                  (if e.2 then (x.2.2 b).2 else (x.2.2 b).1),
                 max (if e.1 then (x.2.2 a).2 else (x.2.2 a).1)
                  (if e.2 then (x.2.2 b).2 else (x.2.2 b).1)))))
          ∂(Measure.pi fun _ : (Fin n × Fin n) ⊕ Fin n => gaussianReal 0 1)| ≤
      C / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2)
  have hmono : ∀ x C C', C ≤ C' → Q x C → Q x C' :=
    fun x C C' hCC' hQ hxy hdisj β h q qhat hx hqhat N =>
      (hQ hxy hdisj β h q qhat hx hqhat N).trans (div_le_div_of_nonneg_right hCC' (by positivity))
  have hex : ∀ x, ∃ C : ℝ, Q x C := by
    intro x
    by_cases hg : (∀ v, (x.2.2 v).1 ≠ (x.2.2 v).2) ∧
        (∀ u v : Fin (2 * m), u ≠ v →
          (x.2.2 u).1 ≠ (x.2.2 v).1 ∧ (x.2.2 u).1 ≠ (x.2.2 v).2 ∧
          (x.2.2 u).2 ≠ (x.2.2 v).1 ∧ (x.2.2 u).2 ≠ (x.2.2 v).2)
    · obtain ⟨C, -, hCb⟩ := sk_hanen_full_pairings_gaussian_data hΘ m n x.1 x.2.1 x.2.2
        hg.1 hg.2
      exact ⟨C, fun _ _ => hCb⟩
    · exact ⟨1, fun hxy hdisj => absurd ⟨hxy, hdisj⟩ hg⟩
  obtain ⟨K, hK, hKb⟩ := Finite.exists_ge_forall_of_monotone hmono hex 1
  exact ⟨K, one_pos.trans_le hK, fun β h q qhat hx hqhat N P₀ P pairMap hxy hdisj =>
    hKb (P₀, P, pairMap) hxy hdisj β h q qhat hx hqhat N⟩

/-- **E3d, same pairing.** The coupled mean of the square of the block product of full
rectangles is `(4 A² / (N+1))^m` up to `O((N+1)^{-(2m+1)/2})`. -/
theorem sk_hanen_full_pairing_sq {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * √q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
      ∀ (N : ℕ)
      (P₀ : Finpartition.Pairing (univ : Finset (Fin (2 * m))))
      (pairMap : Fin (2 * m) → Fin n × Fin n), (∀ v, (pairMap v).1 ≠ (pairMap v).2) →
      (∀ u v : Fin (2 * m), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
              skRectOverlap% N σ (pairMap u).1 (pairMap u).2 (pairMap v).1 (pairMap v).2) *
            P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
              skRectOverlap% N σ (pairMap u).1 (pairMap u).2 (pairMap v).1 (pairMap v).2)) -
        (4 * skPairLimitVariance β q qhat / ((N : ℝ) + 1)) ^ m| ≤
        K / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K, hK, hKb⟩ := sk_hanen_full_pairings_gaussian hΘ m n
  obtain ⟨A, hA⟩ := hΘ.exists_skPairLimitVariance_mem_Icc
  refine ⟨K, hK, ?_⟩
  intro β h q qhat hx hqhat N P₀ pairMap hxy hdisj
  have hvar : 0 ≤ skPairLimitVariance β q qhat := hqhat ▸ (hA hx).1
  have h1 := hKb β h q qhat hx hqhat N P₀ P₀ pairMap hxy hdisj
  rw [integral_pi_gaussian_rect_pairing_sq pairMap hxy hdisj _ P₀,
    Real.sq_sqrt hvar, ← mul_pow] at h1
  have e : ∀ X : ℝ, ((N : ℝ) + 1)⁻¹ * (4 * X) = 4 * X / ((N : ℝ) + 1) :=
    fun X => inv_mul_eq_div _ _
  simp only [e] at h1
  exact h1

/-- **E3d, different pairings.** For two different pairings the coupled mean of the product of
the two block products of full rectangles is `O((N+1)^{-(2m+1)/2})`: the Gaussian reference
vanishes, because a block of one pairing that is not a block of the other occurs once. -/
theorem sk_hanen_full_pairings_of_ne {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ)
      (P₀ P : Finpartition.Pairing (univ : Finset (Fin (2 * m)))), P ≠ P₀ →
      ∀ (pairMap : Fin (2 * m) → Fin n × Fin n), (∀ v, (pairMap v).1 ≠ (pairMap v).2) →
      (∀ u v : Fin (2 * m), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          P₀.val.blockProduct (Renormalization.pairWeight fun u v =>
              skRectOverlap% N σ (pairMap u).1 (pairMap u).2 (pairMap v).1 (pairMap v).2) *
            P.val.blockProduct (Renormalization.pairWeight fun u v =>
              skRectOverlap% N σ (pairMap u).1 (pairMap u).2 (pairMap v).1 (pairMap v).2))| ≤
        K / ((N : ℝ) + 1) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨K, hK, hKb⟩ := sk_hanen_full_pairings_gaussian hΘ m n
  refine ⟨K, hK, ?_⟩
  intro β h q hx N P₀ P hne pairMap hxy hdisj
  have h1 := hKb β h q _ hx rfl N P₀ P pairMap hxy hdisj
  rw [integral_pi_gaussian_rect_pairings_of_ne pairMap hxy hdisj _ P₀ P hne, mul_zero,
    sub_zero] at h1
  exact h1

end SpinGlasses

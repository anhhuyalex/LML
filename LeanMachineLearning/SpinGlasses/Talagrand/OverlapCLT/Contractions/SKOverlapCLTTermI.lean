/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Subtype
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.CavityPath
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrderFinite
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTFreshContractions
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityDecoupledMonomials
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductExpansion
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Quantitative fresh-factor contractions for term I

Combine the exact fresh-replica contraction with Eq. (1.298), both for the spin-weighted
product and for the unweighted product. This gives each summand of Talagrand's Eq. (1.312)
with its correct error; its outer factor `1/(N+1)` supplies the final extra inverse power.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **A bounded last-site factor contracted against a product of truncated overlaps.** Let `Wl`
be a factor of the last spins, bounded by `16`, whose decoupled average against the old-spin
product `G` is `coef * ν₀(G)` exactly, with `|coef| ≤ 2`. Then the full average satisfies the same
identity up to `C/(N+1)^((card s+1)/2)`, by Eq. (1.298) for `G * Wl` and for `G`. The constant
precedes the temperature, the field and all labels. This is the common quantitative step of the
pair-type and single-type leading factors. -/
theorem sk_cavity_prod_contraction_compare
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R κ : Type*} [Fintype R] (s : Finset κ) {ι : κ → Type*} [∀ j, Fintype (ι j)]
    (c : ∀ j, ι j → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ (N : ℕ) (A B : ∀ j, ι j → R), (∀ j ∈ s, ∀ i, A j i ≠ B j i) →
      ∀ Wl : (R → ℤˣ) → ℝ, (∀ ε, |Wl ε| ≤ 16) → ∀ coef : ℝ, |coef| ≤ 2 →
      ∀ G : (R → Fin N → ℤˣ) → ℝ, (∀ ρ, G ρ = ∏ j ∈ s, ∑ i : ι j, c j i * ((N + 1 : ℝ)⁻¹ *
        ((fun v : Fin N => (ρ (A j i) v : ℝ)) ⬝ᵥ fun v : Fin N => (ρ (B j i) v : ℝ)) - q)) →
      ∀ ν : ((R → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : R → Fin (N + 1) → ℤˣ,
          G (fun r i => σ r i.castSucc) * Wl (fun r => σ r (Fin.last N))
        ∂(Measure.pi fun _ : R =>
          Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
        coef * ∫ g', ∫ ρ : R → Fin N → ℤˣ, G ρ
          ∂(Measure.pi fun _ : R => Measure.count.tilted fun r : Fin N → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (r i : ℝ))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) →
    |ν (fun σ => G (fun r v => σ r v.castSucc) * Wl (fun r => σ r (Fin.last N))) -
      coef * ν (fun σ => G (fun r v => σ r v.castSucc))| ≤
      C / ((N : ℝ) + 1) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := sk_cavity_lincomb_first_order_finset hΘ (R := R) s 16 c
  obtain ⟨C₁, hC₁0, hC₁⟩ := sk_cavity_lincomb_old_spin_compare_uniform hΘ (R := R) s c
  refine ⟨C₀ + 2 * C₁, by positivity, ?_⟩
  intro β h q hx N A B hAB Wl hWl coef hcoef G hG ν hν hexact
  obtain rfl : G = _ := funext hG
  have ht₀ := hC₀ β h q hx N A B hAB (fun σ => Wl fun r => σ r (Fin.last N)) (fun _ => hWl _) _
    fun _ => rfl
  simp only [mul_comm (Wl _)] at ht₀
  rw [hexact] at ht₀
  simp only [hν]
  refine (abs_sub_le _ _ _).trans ((add_le_add ht₀ ?_).trans_eq (add_div _ _ _).symm)
  rw [← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul hcoef ((abs_sub_comm _ _).trans_le (hC₁ β h q hx N A B hAB _ fun _ => rfl))
    (abs_nonneg _) zero_le_two

/-- **From a sum over matching factors to their multiplicity.** Let `P` be the class of the selected
factor `p`. Suppose that for every other factor `u` the quantity `X u` is `a₂ Y u` when `u` is in
the class and `0` otherwise, up to an error, and that `Y` is constant on the class. Then the sum of
the `X u`, divided by `N + 1`, is `a₂ / (N + 1)` times the number of other factors in the class
times the value of `Y` at any of them, `u₀`. -/
theorem abs_inv_succ_mul_sum_erase_sub_class_card_mul_le {J : Type*} [Fintype J] [DecidableEq J]
    {p u₀ : J} {P : J → Prop} [DecidablePred P] (hp : P p) {a₂ : ℝ} {X Y : J → ℝ}
    {C : {u // u ≠ p} → ℝ} (N : ℕ)
    (href : ((univ.filter P).erase p).Nonempty → u₀ ∈ (univ.filter P).erase p)
    (hY : ∀ u, u ≠ p → P u → u₀ ≠ p → P u₀ → Y u = Y u₀)
    (h : ∀ u : {u // u ≠ p}, |X u - (if P u then a₂ else 0) * Y u| ≤
      C u / ((N : ℝ) + 1) ^ (((Fintype.card J - 2 + 1 : ℕ) : ℝ) / 2)) :
    |(N + 1 : ℝ)⁻¹ * (∑ u ∈ univ.erase p, X u) -
      a₂ / (N + 1 : ℝ) * (((univ.filter P).card - 1 : ℕ) : ℝ) * Y u₀| ≤
      (∑ u, C u) / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  have hsum : ∑ u ∈ univ.erase p, (if P u then a₂ else 0) * Y u =
      a₂ * ((((univ.filter P).card - 1 : ℕ) : ℝ) * Y u₀) := by
    have hcard : (univ.filter P).card - 1 = ((univ.erase p).filter P).card := by
      rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨mem_univ p, hp⟩)]
    have hconst : (((univ.erase p).filter P).card : ℝ) * Y u₀ =
        ∑ _u ∈ (univ.erase p).filter P, Y u₀ := by rw [sum_const, nsmul_eq_mul]
    rw [hcard, hconst, mul_sum, sum_filter]
    refine sum_congr rfl fun u hu => ?_
    split_ifs with hPu
    · have hup := ne_of_mem_erase hu
      have hu₀ := href ⟨u, mem_erase.2 ⟨hup, mem_filter.2 ⟨mem_univ u, hPu⟩⟩⟩
      rw [hY u hup hPu (ne_of_mem_erase hu₀) (mem_filter.1 (mem_of_mem_erase hu₀)).2]
    · exact zero_mul _
  have hC : 0 ≤ ∑ u, C u := sum_nonneg fun u _ =>
    by simpa using (le_div_iff₀ (by positivity)).1 ((abs_nonneg _).trans (h u))
  have hs := abs_inv_succ_mul_sum_sub_le _ _ C (Fintype.card J - 2) N h
  have hsub (f : J → ℝ) : ∑ u ∈ univ.erase p, f u = ∑ u : {u // u ≠ p}, f u :=
    sum_subtype _ (by simp) f
  rw [← hsub, ← hsub fun u => (if P u then a₂ else 0) * Y u, hsum] at hs
  refine (congrArg abs (by ring)).trans_le (hs.trans (div_le_div_of_nonneg_left hC (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) N])
      (div_le_div_of_nonneg_right ?_ zero_le_two))))
  exact_mod_cast (show Fintype.card J + 1 ≤ Fintype.card J - 2 + 3 by omega)

/-- The differences of the covariances `b(0) = q̂ - q²`, `b(1) = q - q²` and `b(2) = 1 - q²` that a
pair and a single factor produce: `b(2) - 2 b(1) + b(0) = 1 - 2q + q̂` for a pair and
`b(1) - b(0) = q - q̂` for a single factor. -/
theorem ite_skCavityBUnscaled_difference (T : Bool) (q qh : ℝ) :
    (if T then skCavityBUnscaled q qh 2 - 2 * skCavityBUnscaled q qh 1 + skCavityBUnscaled q qh 0
      else skCavityBUnscaled q qh 1 - skCavityBUnscaled q qh 0) =
      if T then qh - 2 * q + 1 else q - qh := by
  split_ifs
  · norm_num [skCavityBUnscaled_def]
    ring
  · simp [skCavityBUnscaled_def]

/-- **The contraction of two flagged factors, Eqs. (1.312) and (1.316).** Let `p` be a pair or a
single factor and `u ≠ p` any factor. The average of the last-site parts of `p` and `u` times the
truncations of the remaining factors is a coefficient times the average of these truncations, up to
`O(k - 1)`, where `k` is the number of factors. The coefficient is `1 - 2q + q̂` for two pairs with
the same labels, `q - q̂` for two singles with the same label, and `0` otherwise. The constant
precedes the model parameters, the site count and the labels. -/
theorem sk_cavity_flagged_contraction_uniform {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) {R J : Type*} [Fintype R] [Fintype J] [DecidableEq R]
    [DecidableEq J] (L S : J → Bool) (p u : J) (hup : u ≠ p) (hLp : L p = true)
    (hLS : S p = false → S u = true → L u = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qh : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qh →
      ∀ (N : ℕ) (a b : J → R),
      (∀ j, L j = true → S j = true → a j ≠ b j) →
      (S p = true → L u = true → S u = true → ¬(a p = b u ∧ b p = a u)) →
      ∀ (V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ) (e : J → (R ⊕ (J ⊕ J) → ℤˣ) → ℝ)
        (ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ),
      V = skReplicaOverlapStat% N N q L S a b →
      (∀ j ε, e j ε = (if L j then (ε (.inl (a j)) : ℝ) - (ε (.inr (.inl j)) : ℝ)
          else (ε (.inr (.inl j)) : ℝ)) *
        (if S j then (ε (.inl (b j)) : ℝ) - (ε (.inr (.inr j)) : ℝ)
          else (ε (.inr (.inr j)) : ℝ))) →
      (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |ν (fun σ => (∏ j ∈ (univ.erase p).erase u, V j (fun r v => σ r v.castSucc)) *
        (e p (fun r => σ r (Fin.last N)) * e u (fun r => σ r (Fin.last N)))) -
      (if L u = true ∧ S u = S p ∧ a u = a p ∧ (S p = true → b u = b p) then
        if S p then qh - 2 * q + 1 else q - qh else 0) *
        ν (fun σ => ∏ j ∈ (univ.erase p).erase u, V j (fun r v => σ r v.castSucc))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J - 2 + 1 : ℕ) : ℝ) / 2) := by
  let c : J → Bool × Bool → ℝ := fun j i =>
    (if L j then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
      (if S j then if i.2 then 1 else -1 else if i.2 then 1 else 0)
  obtain ⟨C, hC0, hC⟩ := sk_cavity_prod_contraction_compare hΘ (R := R ⊕ (J ⊕ J))
    ((univ.erase p).erase u) c
  refine ⟨C, hC0, ?_⟩
  intro β h q qh hx hqh N a b hab hswap V e ν hVe he hν
  have hfix := hΘ.fixedPoint hx
  have hcard : ((univ.erase p).erase u).card = Fintype.card J - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hup, mem_univ u⟩), card_erase_of_mem (mem_univ p),
      card_univ, Nat.sub_sub]
  have hne (j : J) (i : Bool × Bool) := flagged_pair_ne (a j) (b j) j (L j) (S j) (hab j) i
  have hV (j : J) (ρ : R ⊕ (J ⊕ J) → Fin N → ℤˣ) : _ = V j ρ :=
    (sum_centered_pairs_eq_fresh_overlap (fun (s : Fin N → ℤˣ) v => (s v : ℝ)) ρ (a j) (b j) j
      (L j) (S j) (N + 1 : ℝ)⁻¹ q).trans (by simp only [hVe])
  have hV' (j : J) (σ : R ⊕ (J ⊕ J) → Fin (N + 1) → ℤˣ) : _ = V j fun r v => σ r v.castSucc :=
    (sum_centered_pairs_eq_fresh_overlap
      (fun (s : Fin (N + 1) → ℤˣ) (v : Fin N) => (s v.castSucc : ℝ)) σ (a j)
      (b j) j (L j) (S j) (N + 1 : ℝ)⁻¹ q).trans (by simp only [hVe])
  have hp (σ : R ⊕ (J ⊕ J) → Fin (N + 1) → ℤˣ) : _ = e p fun r => σ r (Fin.last N) :=
    (sum_flagged_spin_pairs (fun r => σ r (Fin.last N)) (a p) (b p) p (L p) (S p) q).trans
      (by simp [hLp, he])
  have hu (σ : R ⊕ (J ⊕ J) → Fin (N + 1) → ℤˣ) : _ = e u fun r => σ r (Fin.last N) :=
    (sum_flagged_spin_pairs (fun r => σ r (Fin.last N)) (a u) (b u) u (L u) (S u) 0).trans
      (by simp [he])
  have hexact := sk_cavity_decoupled_endpoint_pair_cov_lincomb N β q h hfix qh
    ((integral_tanh_pow_mul_z_sqrt_eq β q h 4).symm.trans hqh) (c p) (hne p) (c u) (hne u)
    fun ρ => ∏ j ∈ (univ.erase p).erase u, V j ρ
  have hsum := flagged_coincidence_sum (skCavityBUnscaled q qh) hup.symm (S p) (L u) (S u)
    (hab p hLp) (hab u) hswap hLS
  simp only [sub_zero] at hu
  simp only [c, hp, hu] at hexact
  simp only [hLp, Bool.true_and, ite_true, hsum, ite_skCavityBUnscaled_difference] at hexact
  have he4 (j : J) (ε : R ⊕ (J ⊕ J) → ℤˣ) : |e j ε| ≤ 4 :=
    (congrArg abs (he j ε)).trans_le (abs_flagged_factor_le _ _ _ _ _ _)
  have ha₁ := tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint hfix
  have ha₂ := abs_sub_integral_tanh_fourth_le_one_of_fixedPoint hfix
  rw [hqh] at ha₁ ha₂
  have ht := hC β h q hx N _ _ (fun j _ i => hne j i) (fun ε => e p ε * e u ε)
    (fun ε => (abs_mul_le_mul_of_abs_le (he4 p ε) (he4 u ε)).trans (by norm_num))
    (if L u = true ∧ S u = S p ∧ a u = a p ∧ (S p = true → b u = b p) then
        if S p then qh - 2 * q + 1 else q - qh else 0) (by
      split_ifs
      · exact abs_le.2 ⟨by linarith only [ha₁.1], by linarith only [ha₁.2]⟩
      · exact ha₂.trans one_le_two
      · simp) _ (fun _ => rfl) ν hν
  simp only [c, dotProduct, hV, hV', hcard] at ht
  exact ht hexact

/-- **Term I with the actual multiplicity of the leading factor, Eqs. (1.312) and (1.316).** The
selected factor `p` is a pair or a single factor, and `cls` is the class of the factors of the same
type with the same labels. The terms of the last-site expansion with one more correction add up to
`(card cls - 1) / (N + 1)` times the coefficient of `sk_cavity_flagged_contraction_uniform` times
the average of the product with `p` and one more member `u₀` of the class removed. If `p` is the
only member then the coefficient is zero and `u₀` is arbitrary. The constant precedes the model
parameters, the site count and the labels. -/
theorem sk_cavity_term_I_multiplicity {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [Fintype J] [DecidableEq J] (L S : J → Bool) (p : J)
    (hLp : L p = true) (hLS : S p = false → ∀ u, S u = true → L u = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qh : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qh →
      ∀ (N : ℕ) (a b : J → R),
      (∀ j, L j = true → S j = true → a j ≠ b j) →
      (S p = true → ∀ u, L u = true → S u = true → ¬(a p = b u ∧ b p = a u)) →
      ∀ (V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ) (e : J → (R ⊕ (J ⊕ J) → ℤˣ) → ℝ)
        (ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ),
      V = skReplicaOverlapStat% N N q L S a b →
      (∀ j ε, e j ε = (if L j then (ε (.inl (a j)) : ℝ) - (ε (.inr (.inl j)) : ℝ)
          else (ε (.inr (.inl j)) : ℝ)) *
        (if S j then (ε (.inl (b j)) : ℝ) - (ε (.inr (.inr j)) : ℝ)
          else (ε (.inr (.inr j)) : ℝ))) →
      (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    ∀ {a₂ : ℝ} {cls : Finset J} {u₀ : J}, a₂ = (if S p then qh - 2 * q + 1 else q - qh) →
      (∀ u, u ∈ cls ↔ L u = true ∧ S u = S p ∧ a u = a p ∧ (S p = true → b u = b p)) →
      ((cls.erase p).Nonempty → u₀ ∈ cls.erase p) →
    |(N + 1 : ℝ)⁻¹ * (∑ u ∈ univ.erase p,
        ν (fun σ => (∏ j ∈ (univ.erase p).erase u, V j (fun r v => σ r v.castSucc)) *
          (e p (fun r => σ r (Fin.last N)) * e u (fun r => σ r (Fin.last N))))) -
      a₂ / (N + 1 : ℝ) * ((cls.card - 1 : ℕ) : ℝ) *
        ν (fun σ => ∏ j ∈ (univ.erase p).erase u₀, V j (fun r v => σ r v.castSucc))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  classical
  choose C hC0 hC using fun u : {u // u ≠ p} =>
    sk_cavity_flagged_contraction_uniform hΘ (R := R) L S p u u.property hLp fun h => hLS h u
  refine ⟨∑ u, C u + 1, add_pos_of_nonneg_of_pos (sum_nonneg fun u _ => (hC0 u).le) one_pos, ?_⟩
  intro β h q qh hx hqh N a b hab hswap V e ν hV he hν a₂ cls u₀ ha₂ hcls href
  obtain rfl : cls = univ.filter fun u =>
    L u = true ∧ S u = S p ∧ a u = a p ∧ (S p = true → b u = b p) := by ext u; simp [hcls]
  subst ha₂
  refine (abs_inv_succ_mul_sum_erase_sub_class_card_mul_le
    (P := fun u => L u = true ∧ S u = S p ∧ a u = a p ∧ (S p = true → b u = b p))
    (X := fun u => ν fun σ => (∏ j ∈ (univ.erase p).erase u, V j (fun r v => σ r v.castSucc)) *
      (e p (fun r => σ r (Fin.last N)) * e u (fun r => σ r (Fin.last N))))
    (Y := fun u => ν fun σ => ∏ j ∈ (univ.erase p).erase u, V j (fun r v => σ r v.castSucc))
    ⟨hLp, rfl, rfl, fun _ => rfl⟩ N href (fun u hup hu hu₀p hu₀ => ?_)
    fun u => hC u β h q qh hx hqh N a b hab (fun h => hswap h u) V e ν hV he hν).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  rw [hν, hν]
  subst hV
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  exact integral_fresh_overlap_prod_erase_eq (Measure.count.tilted ((skEnergy% N β h) g))
    (fun (s : Fin (N + 1) → ℤˣ) (v : Fin N) => (s v.castSucc : ℝ))
    (N + 1 : ℝ)⁻¹ q a b L S (univ.erase p) (mem_erase.2 ⟨hup, mem_univ u⟩)
    (mem_erase.2 ⟨hu₀p, mem_univ u₀⟩) (hu.1.trans hu₀.1.symm) (hu.2.1.trans hu₀.2.1.symm)
    (fun _ => hu.2.2.1.trans hu₀.2.2.1.symm)
    fun hs => (hu.2.2.2 (hu.2.1 ▸ hs)).trans (hu₀.2.2.2 (hu.2.1 ▸ hs)).symm

end SpinGlasses

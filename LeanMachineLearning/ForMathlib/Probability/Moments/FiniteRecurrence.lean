/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Uniform error propagation through a two-factor moment recurrence

An approximate recurrence removes two selected factors, with one inverse system-size
factor. If a reference family satisfies the same recurrence exactly, the error retains
its degree-dependent scale. This abstracts the three moment inductions in Talagrand 1.10.
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

/-- Rescaling a degree-dependent moment error leaves an inverse-square-root error, and conversely.
The degree parameter may be any real number, and the scale may be any positive real. -/
theorem abs_normalized_moment_sub_le_iff {m r X G C : ℝ} (hm : 0 < m) :
    |m ^ r * X - G| ≤ C / Real.sqrt m ↔ |X - G / m ^ r| ≤ C / m ^ (r + 1 / 2) := by
  have hp : 0 < m ^ r := Real.rpow_pos_of_pos hm r
  have he : |X - G / m ^ r| = |m ^ r * X - G| / m ^ r := by
    rw [show X - G / m ^ r = (m ^ r * X - G) / m ^ r by field_simp, abs_div, abs_of_pos hp]
  have hC : C / m ^ (r + 1 / 2) = C / Real.sqrt m / m ^ r := by
    rw [Real.rpow_add hm, ← Real.sqrt_eq_rpow, mul_comm, ← div_div]
  rw [he, hC, div_le_div_iff_of_pos_right hp]

/-- Deleting two different elements lowers the cardinality of a finite set by two. -/
theorem _root_.Finset.card_erase_erase_add_two {J : Type*} [DecidableEq J] {s : Finset J} {p u : J}
    (hp : p ∈ s) (hu : u ∈ s.erase p) : ((s.erase p).erase u).card + 2 = s.card := by
  rw [← Finset.card_erase_add_one hp, ← Finset.card_erase_add_one hu]

/-- Deleting two elements outside a class does not change the class. -/
theorem _root_.Finset.filter_erase_erase_of_not {J : Type*} [DecidableEq J] (s : Finset J)
    {Q : J → Prop} [DecidablePred Q] {p u : J} (hp : ¬Q p) (hu : ¬Q u) :
    ((s.erase p).erase u).filter Q = s.filter Q := by
  rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_notMem fun h => hp (by simp_all),
    Finset.erase_eq_of_notMem fun h => hu (by simp_all)]

/-- A product of class moments satisfies the same two-factor recurrence as each class.
The class index set is any finite set, and the coefficient may depend on the class.
Singleton classes vanish; no partner is required in that case. No cancellation or
nonvanishing moment hypothesis is needed, and the identity holds over a commutative semiring. -/
theorem prod_class_moments_erase_pair
    {J K A : Type*} [DecidableEq J] [DecidableEq K] [CommSemiring A]
    (s : Finset J) (t : Finset K) (P : J → Prop) [DecidablePred P]
    (label : J → K) (f : K → ℕ → A) (z : K → A)
    (hfirst : ∀ k, f k 1 = 0)
    (hrec : ∀ k n, f k (n + 2) = (n + 1 : ℕ) * z k * f k n)
    {p u : J} (hp : p ∈ s) (hP : P p) (ht : label p ∈ t)
    (hu : ((s.filter fun j => P j ∧ label j = label p).erase p).Nonempty →
      u ∈ (s.filter fun j => P j ∧ label j = label p).erase p) :
    (∏ k ∈ t, f k ((s.filter fun j => P j ∧ label j = k).card)) =
      (((s.filter fun j => P j ∧ label j = label p).card - 1 : ℕ) : A) *
        z (label p) *
          ∏ k ∈ t, f k (((s.erase p).erase u).filter fun j => P j ∧ label j = k).card := by
  have hpc : p ∈ s.filter fun j => P j ∧ label j = label p :=
    Finset.mem_filter.mpr ⟨hp, hP, rfl⟩
  rw [← Finset.mul_prod_erase t _ ht]
  by_cases hc : ((s.filter fun j => P j ∧ label j = label p).erase p).Nonempty
  · have huc := hu hc
    have hlu := (Finset.mem_filter.mp (Finset.mem_erase.mp huc).2).2.2
    have hcount := Finset.card_erase_erase_add_two hpc huc
    rw [← Finset.filter_erase, ← Finset.filter_erase] at hcount
    rw [← Finset.mul_prod_erase t (fun k => f k (((s.erase p).erase u).filter _).card) ht,
      ← hcount, hrec, Finset.prod_congr rfl fun k hk => by
        rw [← Finset.filter_erase_erase_of_not s (Q := fun j => P j ∧ label j = k) (p := p) (u := u)
          (fun h => (Finset.mem_erase.mp hk).1 h.2.symm)
          fun h => (Finset.mem_erase.mp hk).1 (h.2.symm.trans hlu)]]
    simp only [Nat.add_succ_sub_one]
    ring
  · have hcard : (s.filter fun j => P j ∧ label j = label p).card = 1 := by
      rw [← Finset.card_erase_add_one hpc, Finset.not_nonempty_iff_eq_empty.mp hc,
        Finset.card_empty]
    simp [hcard, hfirst]

/-- One step of a two-factor recurrence with an error. If `F` is `w c / m` times `F'` up to an error
of degree `k`, and `F'` is `G'` up to an error of degree `l = k - 2`, then `F` is `w c / m` times
`G'` up to an error of degree `k`. -/
theorem norm_sub_smul_le_of_two_factor_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' G' : E} {m w c B K₀ K₁ : ℝ} {k l : ℕ} (hm : 0 < m) (hl : l + 2 = k) (hc : |c| ≤ B)
    (hF : ‖F - (w * c / m) • F'‖ ≤ K₀ / m ^ (((k + 1 : ℕ) : ℝ) / 2))
    (hF' : ‖F' - G'‖ ≤ K₁ / m ^ (((l + 1 : ℕ) : ℝ) / 2)) :
    ‖F - (w * c / m) • G'‖ ≤ (K₀ + |w| * B * K₁) / m ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  have hscale : m ^ (((k + 1 : ℕ) : ℝ) / 2) = m * m ^ (((l + 1 : ℕ) : ℝ) / 2) := by
    rw [← hl, show ((l + 2 + 1 : ℕ) : ℝ) / 2 = 1 + ((l + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
      Real.rpow_add hm, Real.rpow_one]
  have hcoeff : ‖w * c / m‖ ≤ |w| * B / m := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) hm.le
  have hB : 0 ≤ B := (abs_nonneg _).trans hc
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((w * c / m) • F') _).trans
    ((add_le_add hF ?_).trans_eq (add_div _ _ _).symm)
  rw [← smul_sub, norm_smul, hscale, ← div_mul_div_comm]
  exact mul_le_mul hcoeff hF' (norm_nonneg _) (by positivity)

/-- An approximate two-factor recurrence, with an arbitrary positive normalization `ν θ N`, has
the same leading term as an exact reference recurrence, with error `K / ν ^ ((card + 1) / 2)`.
The moments take values in any real normed space. The reference agrees on the unselected base
family. All constants precede the parameter and system size; the coefficient may vary with the
parameter but is bounded. A zero recurrence weight needs no lower-degree hypothesis, covering odd
singleton classes. The hypotheses are only needed on a class `V` of families that is stable under
the recurrence, for instance the subsets of a given set. -/
theorem exists_finset_moment_error_of_two_factor_recurrence_normalized_smul
    {J Θ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : J → Prop)
    (valid : Θ → Prop) (F G : Θ → ℕ → Finset J → E)
    (c : Θ → ℝ) (B : ℝ) (hc : ∀ θ, valid θ → |c θ| ≤ B)
    (D : Finset J → J → Finset J) (w : Finset J → J → ℝ)
    (ν : Θ → ℕ → ℝ) (hν : ∀ θ, valid θ → ∀ N, 0 < ν θ N) (V : Finset J → Prop)
    (hD : ∀ s p, V s → p ∈ s → P p → w s p = 0 ∨ V (D s p) ∧ (D s p).card + 2 = s.card)
    (hbase : ∀ s, V s → (∀ p ∈ s, ¬P p) → ∀ θ, valid θ → ∀ N, F θ N s = G θ N s)
    (hG : ∀ s p, V s → p ∈ s → P p → ∀ θ, valid θ → ∀ N,
      G θ N s = (w s p * c θ / ν θ N) • G θ N (D s p))
    (hF : ∀ s p, V s → p ∈ s → P p → ∃ K : ℝ, 0 ≤ K ∧ ∀ θ, valid θ → ∀ N,
      ‖F θ N s - (w s p * c θ / ν θ N) • F θ N (D s p)‖ ≤
        K / ν θ N ^ (((s.card + 1 : ℕ) : ℝ) / 2)) :
    ∀ s, V s → ∃ K : ℝ, 0 < K ∧ ∀ θ, valid θ → ∀ N,
      ‖F θ N s - G θ N s‖ ≤ K / ν θ N ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  classical
  intro s hs
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rw [← hn]
    by_cases hp : (s.filter P).Nonempty
    · obtain ⟨p, hp⟩ := hp
      obtain ⟨hps, hP⟩ := Finset.mem_filter.mp hp
      obtain ⟨K₀, hK₀, hrem⟩ := hF s p hs hps hP
      rcases hD s p hs hps hP with hw | ⟨hsD, hcard⟩
      · refine ⟨K₀ + 1, by positivity, fun θ hθ N => ?_⟩
        rw [hG s p hs hps hP θ hθ N]
        have h := hrem θ hθ N
        simp only [hw, zero_mul, zero_div, zero_smul] at h ⊢
        exact h.trans (div_le_div_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg (hν θ hθ N).le _))
      · obtain ⟨K₁, hK₁, hprev⟩ := ih (D s p).card (by omega) (D s p) hsD rfl
        refine ⟨K₀ + |w s p| * |B| * K₁ + 1, by positivity, fun θ hθ N => ?_⟩
        rw [hG s p hs hps hP θ hθ N]
        exact (norm_sub_smul_le_of_two_factor_step (hν θ hθ N) hcard
          ((hc θ hθ).trans (le_abs_self B)) (hrem θ hθ N) (hprev θ hθ N)).trans
          (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (Real.rpow_nonneg (hν θ hθ N).le _))
    · refine ⟨1, by norm_num, fun θ hθ N => ?_⟩
      have hnone : ∀ p ∈ s, ¬P p := by
        intro p hps hP
        exact hp ⟨p, Finset.mem_filter.mpr ⟨hps, hP⟩⟩
      rw [hbase s hs hnone θ hθ N, sub_self, norm_zero]
      exact div_nonneg zero_le_one (Real.rpow_nonneg (hν θ hθ N).le _)

end ProbabilityTheory

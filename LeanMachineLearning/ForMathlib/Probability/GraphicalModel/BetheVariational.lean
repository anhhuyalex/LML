/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ZeroMargins
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.AttractiveBethe
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Stationary points of the Bethe variational functional

For a pairwise model with positive weights on a finite graph, the Bethe functional
`SimpleGraph.betheFunctional` of positive locally consistent beliefs is stationary along all
variations which preserve local consistency if and only if the beliefs are those of messages `η`:
`p i k = η i k Ψ i k η k i` and `β i ∝ ψ i ∏_{k ∈ N i} ∑ₜ Ψ i k · t η k i t`.  Such messages solve
the belief propagation equations, and the value of the functional there is computed by
`SimpleGraph.sum_bethe_terms_eq_sum_log_sub`.

## Main results

* `SimpleGraph.hasDerivAt_betheFunctional`
* `SimpleGraph.forall_hasDerivAt_betheFunctional_iff_exists_messages`
* `SimpleGraph.message_eq_of_beliefs`: these messages solve the belief propagation equations.

## References

* F. Krzakala and L. Zdeborová, *Statistical Physics Methods in Optimization and Machine
  Learning*, Section 4.2.1.
* J. Yedidia, W. Freeman and Y. Weiss, *Constructing free-energy approximations and generalized
  belief propagation algorithms*, 2005.
-/

@[expose] public section

open Finset Real

namespace SimpleGraph

variable {V X : Type*} [Fintype V] [Fintype X] {G : SimpleGraph V} [DecidableRel G.Adj]
  {β ψ db : V → X → ℝ} {Ψ p dp : V → V → X → X → ℝ} {η : V → V → X → ℝ}

/-- **The derivative of the Bethe functional** along a variation `(db, dp)` of the beliefs. -/
theorem hasDerivAt_betheFunctional (hβ : ∀ i s, 0 < β i s)
    (hp : ∀ i k, G.Adj i k → ∀ s t, 0 < p i k s t) :
    HasDerivAt (fun τ : ℝ => G.betheFunctional ψ Ψ (β + τ • db) (p + τ • dp))
      (∑ i, ∑ s, db i s * (log (ψ i s) + (G.degree i - 1) * (log (β i s) + 1)) +
        (∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, ∑ t,
          dp i k s t * (log (Ψ i k s t) - log (p i k s t) - 1)) / 2) 0 := by
  simp only [betheFunctional_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin (a d : ℝ) : HasDerivAt (fun τ => a + τ * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add a
  have hlog (a d : ℝ) (ha : 0 < a) : HasDerivAt (fun τ => log (a + τ * d)) (d / a) 0 := by
    simpa using (hlin a d).log (by simpa using ha.ne')
  refine HasDerivAt.add (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun s _ => ?_)
    (HasDerivAt.div_const (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun k hk =>
      HasDerivAt.fun_sum fun s _ => HasDerivAt.fun_sum fun t _ => ?_) 2)
  · refine ((hlin (β i s) (db i s)).mul (((hlog _ (db i s) (hβ i s)).const_mul
      ((G.degree i : ℝ) - 1)).const_add (log (ψ i s)))).congr_deriv ?_
    have := (hβ i s).ne'
    simp only [zero_mul, add_zero]
    field_simp
    ring
  · have hik := (mem_neighborFinset ..).1 hk
    refine ((hlin (p i k s t) (dp i k s t)).mul ((hlog _ (dp i k s t)
      (hp i k hik s t)).const_sub (log (Ψ i k s t)))).congr_deriv ?_
    have := (hp i k hik s t).ne'
    simp only [zero_mul, add_zero]
    field_simp
    ring

/-- **Variations supported on messages give a vanishing derivative.** If the edge beliefs are
`η Ψ η`, the derivative along a consistency-preserving variation only involves the vertices. -/
private theorem deriv_bethe_eq_sum_of_messages
    (hdb : ∀ i, ∑ s, db i s = 0) (hrow : ∀ i k, G.Adj i k → ∀ s, ∑ t, dp i k s t = db i s)
    (hsym : ∀ i k s t, dp i k s t = dp k i t s)
    {m : V → V → X → ℝ}
    (hm : ∀ i k, G.Adj i k → ∀ s t, log (Ψ i k s t) - log (p i k s t) = -m i k s - m k i t) :
    ∑ i, ∑ s, db i s * (log (ψ i s) + (G.degree i - 1) * (log (β i s) + 1)) +
        (∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, ∑ t,
          dp i k s t * (log (Ψ i k s t) - log (p i k s t) - 1)) / 2 =
      ∑ i, ∑ s, db i s * (log (ψ i s) + (G.degree i - 1) * log (β i s) -
        ∑ k ∈ G.neighborFinset i, m i k s) := by
  have hedge (i k : V) (h : G.Adj i k) :
      ∑ s, ∑ t, dp i k s t * (log (Ψ i k s t) - log (p i k s t) - 1) =
        -(∑ s, db i s * m i k s) - ∑ t, db k t * m k i t := by
    have h1 : ∑ s, ∑ t, dp i k s t * m i k s = ∑ s, db i s * m i k s :=
      sum_congr rfl fun s _ => by rw [← sum_mul, hrow i k h]
    have h2 : ∑ s, ∑ t, dp i k s t * m k i t = ∑ t, db k t * m k i t := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_mul, ← hrow k i h.symm t]
      exact congrArg (· * _) (sum_congr rfl fun s _ => hsym i k s t)
    have h3 : ∑ s, ∑ t, dp i k s t = 0 := by simp only [hrow i k h, hdb]
    calc ∑ s, ∑ t, dp i k s t * (log (Ψ i k s t) - log (p i k s t) - 1)
        = ∑ s, ∑ t, (-(dp i k s t * m i k s) - dp i k s t * m k i t - dp i k s t) :=
          sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [hm i k h]; ring
      _ = -(∑ s, db i s * m i k s) - ∑ t, db k t * m k i t := by
          simp only [sum_sub_distrib, sum_neg_distrib, h1, h2, h3, sub_zero]
  have hswap : ∑ i, ∑ k ∈ G.neighborFinset i, ∑ t, db k t * m k i t =
      ∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, db i s * m i k s := by
    refine sum_comm' fun i k => ?_
    simp [adj_comm]
  have hE : (∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, ∑ t,
      dp i k s t * (log (Ψ i k s t) - log (p i k s t) - 1)) / 2 =
        -∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, db i s * m i k s := by
    rw [sum_congr rfl fun i _ => sum_congr rfl fun k hk => hedge i k ((mem_neighborFinset ..).1 hk)]
    simp only [sum_sub_distrib, sum_neg_distrib, hswap]
    ring
  rw [hE, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h4 : ∑ k ∈ G.neighborFinset i, ∑ s, db i s * m i k s =
      ∑ s, db i s * ∑ k ∈ G.neighborFinset i, m i k s := by
    rw [sum_comm]
    simp only [mul_sum]
  have h5 : ∑ s, db i s * (log (ψ i s) + (G.degree i - 1) * (log (β i s) + 1)) =
      ∑ s, db i s * (log (ψ i s) + (G.degree i - 1) * log (β i s)) := by
    have h6 : ∑ s, db i s * ((G.degree i : ℝ) - 1) = 0 := by rw [← sum_mul, hdb, zero_mul]
    rw [← add_zero (∑ s, db i s * (log (ψ i s) + (G.degree i - 1) * log (β i s))), ← h6,
      ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [h4, h5, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- Stationarity along variations of one edge belief with fixed margins gives the additive form
of `log Ψ - log p` on that edge. -/
private theorem exists_add_of_edge_stationary
    (hps : ∀ i k s t, p i k s t = p k i t s) (hΨs : ∀ i k s t, Ψ i k s t = Ψ k i t s)
    (h : ∀ dp : V → V → X → X → ℝ, (∀ i k, G.Adj i k → ∀ s, ∑ t, dp i k s t = 0) →
      (∀ i k s t, dp i k s t = dp k i t s) →
      ∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, ∑ t,
        dp i k s t * (log (Ψ i k s t) - log (p i k s t) - 1) = 0)
    {i k : V} (hik : G.Adj i k) :
    ∃ a b : X → ℝ, ∀ s t, log (Ψ i k s t) - log (p i k s t) = a s + b t := by
  classical
  refine exists_add_of_forall_sum_mul_eq_zero _ fun d hdr hdc => ?_
  -- the variation of the edge `ik` alone
  set dp : V → V → X → X → ℝ := fun j l x y =>
    (if j = i ∧ l = k then d x y else 0) + (if j = k ∧ l = i then d y x else 0) with hdp
  have h0 := h dp (fun j l _ x => by
      simp only [hdp, sum_add_distrib]
      split_ifs <;> simp [hdr, hdc])
    fun j l x y => by simp only [hdp, and_comm, add_comm]
  have hsingle (a b : V) (hab : G.Adj a b) (F : X → X → ℝ) :
      ∑ j, ∑ l ∈ G.neighborFinset j, ∑ x, ∑ y,
        (if j = a ∧ l = b then F x y else 0) * (log (Ψ j l x y) - log (p j l x y) - 1) =
        ∑ x, ∑ y, F x y * (log (Ψ a b x y) - log (p a b x y) - 1) := by
    rw [sum_eq_single a (fun j _ hj => by simp [hj]) (by simp),
      sum_eq_single b (fun l _ hl => by simp [hl]) (by simp [hab])]
    simp
  have hswap : ∑ x, ∑ y, d y x * (log (Ψ k i x y) - log (p k i x y) - 1) =
      ∑ x, ∑ y, d x y * (log (Ψ i k x y) - log (p i k x y) - 1) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hΨs k i, hps k i]
  simp only [hdp, add_mul, sum_add_distrib] at h0
  rw [hsingle i k hik, hsingle k i hik.symm fun x y => d y x, hswap] at h0
  have h1 : ∑ x, ∑ y, d x y = 0 := by simp [hdr]
  have h2 : ∑ x, ∑ y, d x y * (log (Ψ i k x y) - log (p i k x y) - 1) =
      ∑ x, ∑ y, d x y * (log (Ψ i k x y) - log (p i k x y)) := by
    simp only [mul_sub _ _ (1 : ℝ), mul_one, sum_sub_distrib, h1, sub_zero]
  rw [h2] at h0
  linarith

omit [Fintype V] [Fintype X] [DecidableRel G.Adj] in
/-- Symmetric edge beliefs for which `log Ψ - log p` is additive on each edge are products of
messages and weights. -/
private theorem exists_messages_of_add (hp : ∀ i k, G.Adj i k → ∀ s t, 0 < p i k s t)
    (hps : ∀ i k s t, p i k s t = p k i t s)
    (hΨ : ∀ i k, G.Adj i k → ∀ s t, 0 < Ψ i k s t) (hΨs : ∀ i k s t, Ψ i k s t = Ψ k i t s)
    (h : ∀ i k, G.Adj i k →
      ∃ a b : X → ℝ, ∀ s t, log (Ψ i k s t) - log (p i k s t) = a s + b t) :
    ∃ η : V → V → X → ℝ, (∀ i k s, 0 < η i k s) ∧
      ∀ i k, G.Adj i k → ∀ s t, p i k s t = η i k s * Ψ i k s t * η k i t := by
  classical
  choose a b hab using h
  -- symmetrize the two potentials
  have hsymm (i k : V) (h : G.Adj i k) (s t : X) :
      log (Ψ i k s t) - log (p i k s t) =
        (a i k h s + b k i h.symm s) / 2 + (a k i h.symm t + b i k h t) / 2 := by
    have h1 := hab i k h s t
    have h2 := hab k i h.symm t s
    rw [hΨs k i, hps k i] at h2
    linear_combination (h1 + h2) / 2
  refine ⟨fun i k s => if h : G.Adj i k then exp (-((a i k h s + b k i h.symm s) / 2)) else 1,
    fun i k s => by dsimp only; split_ifs <;> positivity, fun i k h s t => ?_⟩
  dsimp only
  rw [dite_eq_left h, dite_eq_left h.symm]
  refine log_injOn_pos (hp i k h s t)
    (mul_pos (mul_pos (exp_pos _) (hΨ i k h s t)) (exp_pos _)) ?_
  rw [log_mul (mul_pos (exp_pos _) (hΨ i k h s t)).ne' (exp_pos _).ne',
    log_mul (exp_pos _).ne' (hΨ i k h s t).ne', log_exp, log_exp]
  linear_combination -(hsymm i k h s t)

omit [Fintype V] [DecidableRel G.Adj] in
/-- For consistent beliefs of messages, `β i s = c ψ i s ∏ₖ ∑ₜ Ψ η` says that the coefficient of
the vertex variation at `s` is `-log c`. -/
private theorem eq_mul_prod_iff_log_eq (hβ : ∀ i s, 0 < β i s) (hψ : ∀ i s, 0 < ψ i s)
    (hη : ∀ i k s, 0 < η i k s) (hrow : ∀ i k, G.Adj i k → ∀ s, ∑ t, p i k s t = β i s)
    (hpη : ∀ i k, G.Adj i k → ∀ s t, p i k s t = η i k s * Ψ i k s t * η k i t)
    (i : V) [Fintype (G.neighborSet i)] (s : X) {c : ℝ} (hc : 0 < c) :
    β i s = c * ψ i s * ∏ k ∈ G.neighborFinset i, ∑ t, Ψ i k s t * η k i t ↔
      log (ψ i s) + (G.degree i - 1) * log (β i s) -
        ∑ k ∈ G.neighborFinset i, log (η i k s) = -log c := by
  have hM (k : V) (hk : k ∈ G.neighborFinset i) :
      (∑ t, Ψ i k s t * η k i t) = β i s / η i k s := by
    have hik := (mem_neighborFinset ..).1 hk
    rw [eq_div_iff (hη _ _ _).ne', ← hrow i k hik s, sum_mul]
    exact sum_congr rfl fun t _ => by rw [hpη i k hik]; ring
  have hpos : 0 < ∏ k ∈ G.neighborFinset i, β i s / η i k s :=
    prod_pos fun k _ => div_pos (hβ _ _) (hη _ _ _)
  have hlog : log (c * ψ i s * ∏ k ∈ G.neighborFinset i, β i s / η i k s) =
      log c + log (ψ i s) + (G.degree i * log (β i s) -
        ∑ k ∈ G.neighborFinset i, log (η i k s)) := by
    have hsum : ∑ k ∈ G.neighborFinset i, log (β i s / η i k s) =
        G.degree i * log (β i s) - ∑ k ∈ G.neighborFinset i, log (η i k s) := by
      simp [log_div (hβ i s).ne' (hη i _ s).ne']
    rw [log_mul (mul_pos hc (hψ i s)).ne' hpos.ne', log_mul hc.ne' (hψ i s).ne',
      log_prod fun k _ => (div_pos (hβ _ _) (hη _ _ _)).ne', hsum]
  rw [prod_congr rfl hM, ← log_injOn_pos.eq_iff (hβ i s) (mul_pos (mul_pos hc (hψ i s)) hpos),
    hlog]
  constructor <;> intro h <;> linear_combination -h

/-- Stationarity along the variations of one vertex belief shows that its coefficient does not
depend on the spin. -/
private theorem exists_const_of_vertex_stationary (hβ1 : ∀ i, ∑ s, β i s = 1) (i : V)
    {g : V → X → ℝ}
    (h : ∀ db : V → X → ℝ, (∀ j, ∑ s, db j s = 0) → ∑ j, ∑ s, db j s * g j s = 0) :
    ∃ K : ℝ, ∀ s, g i s = K := by
  classical
  obtain ⟨s₀⟩ : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    simpa using hβ1 i
  refine ⟨g i s₀, fun s => ?_⟩
  set d : X → ℝ := Pi.single s 1 - Pi.single s₀ 1 with hd
  have hdb0 (j : V) : ∑ x, (Pi.single i d : V → X → ℝ) j x = 0 := by
    rcases eq_or_ne j i with rfl | hj
    · simp [hd]
    · simp [hj]
  have h0 := h (Pi.single i d) hdb0
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h0
  simp only [Pi.single_eq_same, hd, Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.single_apply,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h0
  linear_combination h0

/-- **Stationary points of the Bethe functional are belief propagation beliefs**
(Krzakala–Zdeborová, Section 4.2.1). At positive locally consistent beliefs, the derivative
vanishes along every variation preserving local consistency if and only if there are positive
messages `η` with `p i k = η i k Ψ i k η k i` and `β i ∝ ψ i ∏_{k ∈ N i} ∑ₜ Ψ i k · t η k i t`. -/
theorem forall_hasDerivAt_betheFunctional_iff_exists_messages (hβ : ∀ i s, 0 < β i s)
    (hβ1 : ∀ i, ∑ s, β i s = 1) (hp : ∀ i k, G.Adj i k → ∀ s t, 0 < p i k s t)
    (hrow : ∀ i k, G.Adj i k → ∀ s, ∑ t, p i k s t = β i s)
    (hps : ∀ i k s t, p i k s t = p k i t s) (hψ : ∀ i s, 0 < ψ i s)
    (hΨ : ∀ i k, G.Adj i k → ∀ s t, 0 < Ψ i k s t) (hΨs : ∀ i k s t, Ψ i k s t = Ψ k i t s) :
    (∀ (db : V → X → ℝ) (dp : V → V → X → X → ℝ), (∀ i, ∑ s, db i s = 0) →
        (∀ i k, G.Adj i k → ∀ s, ∑ t, dp i k s t = db i s) → (∀ i k s t, dp i k s t = dp k i t s) →
        HasDerivAt (fun τ : ℝ => G.betheFunctional ψ Ψ (β + τ • db) (p + τ • dp)) 0 0) ↔
      ∃ η : V → V → X → ℝ, (∀ i k s, 0 < η i k s) ∧
        (∀ i k, G.Adj i k → ∀ s t, p i k s t = η i k s * Ψ i k s t * η k i t) ∧
        ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ s,
          β i s = c * ψ i s * ∏ k ∈ G.neighborFinset i, ∑ t, Ψ i k s t * η k i t := by
  constructor
  · intro h
    replace h (db : V → X → ℝ) (dp : V → V → X → X → ℝ) (h1 : ∀ i, ∑ s, db i s = 0)
        (h2 : ∀ i k, G.Adj i k → ∀ s, ∑ t, dp i k s t = db i s)
        (h3 : ∀ i k s t, dp i k s t = dp k i t s) :=
      (hasDerivAt_betheFunctional (ψ := ψ) (Ψ := Ψ) (db := db) (dp := dp) hβ hp).unique
        (h db dp h1 h2 h3)
    obtain ⟨η, hη, hpη⟩ := exists_messages_of_add hp hps hΨ hΨs fun i k hik =>
      exists_add_of_edge_stationary hps hΨs (fun dp hdp hsym => by
        simpa using h 0 dp (fun _ => by simp) (fun i k hik s => by simpa using hdp i k hik s) hsym)
        hik
    refine ⟨η, hη, hpη, fun i => ?_⟩
    obtain ⟨K, hK⟩ := exists_const_of_vertex_stationary hβ1 i
      (g := fun i s => log (ψ i s) + (G.degree i - 1) * log (β i s) -
        ∑ k ∈ G.neighborFinset i, log (η i k s)) fun db hdb => by
      -- vary the vertex beliefs, and the edge beliefs as products with the neighbouring ones
      set dp : V → V → X → X → ℝ := fun j k x y => db j x * β k y + β j x * db k y with hdp
      have hrowd : ∀ j k, G.Adj j k → ∀ x, ∑ y, dp j k x y = db j x := fun j k _ x => by
        simp only [hdp, sum_add_distrib, ← mul_sum, hβ1, hdb, mul_one, mul_zero, add_zero]
      have hsym : ∀ j k x y, dp j k x y = dp k j y x := fun j k x y => by simp only [hdp]; ring
      rw [← deriv_bethe_eq_sum_of_messages (ψ := ψ) (β := β) (Ψ := Ψ) (p := p) hdb hrowd hsym
        (m := fun j k x => log (η j k x))
        fun j k hjk x y => by
          rw [hpη j k hjk, log_mul (mul_pos (hη _ _ _) (hΨ j k hjk x y)).ne' (hη _ _ _).ne',
            log_mul (hη _ _ _).ne' (hΨ j k hjk x y).ne']
          ring]
      exact h db dp hdb hrowd hsym
    refine ⟨exp (-K), exp_pos _, fun s => ?_⟩
    rw [eq_mul_prod_iff_log_eq hβ hψ hη hrow hpη i s (exp_pos _), log_exp, neg_neg]
    exact hK s
  · rintro ⟨η, hη, hpη, hb⟩ db dp hdb hdrow hdsym
    refine (hasDerivAt_betheFunctional hβ hp).congr_deriv ?_
    rw [deriv_bethe_eq_sum_of_messages hdb hdrow hdsym (m := fun i k s => log (η i k s))
      fun i k h s t => by
        rw [hpη i k h, log_mul (mul_pos (hη _ _ _) (hΨ i k h s t)).ne' (hη _ _ _).ne',
          log_mul (hη _ _ _).ne' (hΨ i k h s t).ne']
        ring]
    refine sum_eq_zero fun i _ => ?_
    obtain ⟨c, hc, hci⟩ := hb i
    simp only [fun s => (eq_mul_prod_iff_log_eq hβ hψ hη hrow hpη i s hc).1 (hci s), ← sum_mul,
      hdb, zero_mul]

omit [Fintype V] [DecidableRel G.Adj] in
/-- **The messages of consistent beliefs solve the belief propagation equations**: dividing the
vertex belief `β i` by the message `η i k` removes the factor of the neighbour `k`. -/
theorem message_eq_of_beliefs [DecidableEq V] {η : V → V → X → ℝ} {i k : V}
    [Fintype (G.neighborSet i)]
    (hik : G.Adj i k) {s : X} (hrow : ∑ t, p i k s t = β i s) (hβ : β i s ≠ 0)
    (hp : ∀ t, p i k s t = η i k s * Ψ i k s t * η k i t) {c : ℝ}
    (hb : β i s = c * ψ i s * ∏ j ∈ G.neighborFinset i, ∑ t, Ψ i j s t * η j i t) :
    η i k s = c * ψ i s * ∏ j ∈ (G.neighborFinset i).erase k, ∑ t, Ψ i j s t * η j i t := by
  have hM : β i s = η i k s * ∑ t, Ψ i k s t * η k i t := by
    rw [← hrow, mul_sum]
    exact sum_congr rfl fun t _ => by rw [hp]; ring
  have hne : ∑ t, Ψ i k s t * η k i t ≠ 0 := right_ne_zero_of_mul (hM ▸ hβ)
  refine mul_right_cancel₀ hne ?_
  rw [← hM, mul_assoc, prod_erase_mul _ _ ((mem_neighborFinset ..).2 hik)]
  exact hb

end SimpleGraph

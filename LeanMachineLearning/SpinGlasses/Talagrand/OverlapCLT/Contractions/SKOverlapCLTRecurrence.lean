/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTComparison
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTFreshContractions

/-!
# The last-site recurrence for products of overlap statistics

Talagrand's recurrences (1.313), for a selected pair factor, and (1.320), for a selected single
factor, have the same proof. The last-site expansion writes the moment as a leading term plus the
term I. Once these two are evaluated up to the target order, the products over the first `N` sites
are replaced by products over all sites. This file proves that common step, for an arbitrary
selected factor and arbitrary coefficients in the two evaluations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The recurrence from its leading term and its term I.** Let `p` be a selected factor, `m` a
multiplicity and `u₀ ≠ p` a second factor (needed only when `m ≠ 0`). Suppose that, up to errors
`C₁ / d` and `C₂ / d` with `d = (N+1)^((card J + 1)/2)`, the leading last-site term is
`β² a₁ ν(∏ V) + X` and the term I is `a₂ m / (N+1) ν(∏_{j ≠ p, u₀} V_j)`, for statistics `V` of the
first `N` sites. Then the moments of the full statistics `U` satisfy
`(1 - β² a₁) ν(∏ U) = a₂ m / (N+1) ν(∏_{j ≠ p, u₀} U_j) + X` up to `(C + C₁ + C₂) / d`.
The constant `C` is chosen before the model parameters and the site count. -/
theorem sk_cavity_fresh_recurrence_of_leading_of_term_I (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1)
    {R J : Type*} [Fintype R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (p : J) (hp : (L p || S p) = true)
    (a b : J → R) (hab : ∀ j, L j = true → S j = true → a j ≠ b j)
    (u₀ : J) (m : ℕ) (hu₀ : m ≠ 0 → u₀ ≠ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (∫ t : ℝ, Real.tanh (β * Real.sqrt q * t + h) ^ 2 ∂gaussianReal 0 1 = q) →
      β ^ 2 ≤ β₀ ^ 2 → ∀ N : ℕ,
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ := skReplicaOverlapStat% (N + 1) N q L S a b
    let V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ := skReplicaOverlapStat% N N q L S a b
    let ep : J → (R ⊕ (J ⊕ J) → ℤˣ) → ℝ := fun j ε =>
      (if L j then (ε (.inl (a j)) : ℝ) - (ε (.inr (.inl j)) : ℝ)
        else (ε (.inr (.inl j)) : ℝ)) *
      (if S j then (ε (.inl (b j)) : ℝ) - (ε (.inr (.inr j)) : ℝ)
        else (ε (.inr (.inr j)) : ℝ))
    let ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun f =>
      ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    ∀ {a₁ a₂ X C₁ C₂ : ℝ}, |a₁| ≤ 3 → |a₂| ≤ 1 →
    |ν (fun σ => (∏ j ∈ Finset.univ.erase p, V j (fun r v => σ r v.castSucc)) *
        ep p (fun r => σ r (Fin.last N))) -
      (β ^ 2 * a₁ * ν (fun σ => ∏ j, V j (fun r v => σ r v.castSucc)) + X)| ≤
      C₁ / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) →
    |(N + 1 : ℝ)⁻¹ * (∑ u ∈ Finset.univ.erase p,
        ν (fun σ => (∏ j ∈ (Finset.univ.erase p).erase u, V j (fun r v => σ r v.castSucc)) *
          (ep p (fun r => σ r (Fin.last N)) * ep u (fun r => σ r (Fin.last N))))) -
      (a₂ / (N + 1 : ℝ)) * (m : ℝ) *
        ν (fun σ => ∏ j ∈ (Finset.univ.erase p).erase u₀, V j (fun r v => σ r v.castSucc))| ≤
      C₂ / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) →
    |(1 - β ^ 2 * a₁) * ν (fun σ => ∏ j, U j σ) -
      (a₂ / (N + 1 : ℝ)) * (m : ℝ) *
        ν (fun σ => ∏ j ∈ (Finset.univ.erase p).erase u₀, U j σ) - X| ≤
      (C + C₁ + C₂) / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  let Q := R ⊕ (J ⊕ J)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let base : Finset J := Finset.univ.erase p
  let del : Finset J := base.erase u₀
  let c : J → Bool × Bool → ℝ := fun j i =>
    (if L j then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
    (if S j then if i.2 then 1 else -1 else if i.2 then 1 else 0)
  let A : J → Bool × Bool → Q := fun j i =>
    if L j && i.1 then .inl (a j) else .inr (.inl j)
  let B : J → Bool × Bool → Q := fun j i =>
    if S j && i.2 then .inl (b j) else .inr (.inr j)
  obtain ⟨C₀, hC₀, hstep⟩ := sk_overlap_step_expansion β₀ hβ₀ (fun j : base => c j) 4
  obtain ⟨C₃, hC₃, hcomp⟩ := sk_overlap_prod_sub_truncated_le β₀ hβ₀ c 1
  obtain ⟨C₄, hC₄, hdel⟩ :=
    sk_overlap_prod_sub_truncated_le β₀ hβ₀ (fun j : del => c j) 1
  refine ⟨C₀ + 3 * β₀ ^ 2 * C₃ + (m : ℝ) * C₄, by positivity, ?_⟩
  intro β h q hfix hb N Esk U V ep ν a₁ a₂ X C₁ C₂ ha₁ ha₂ hLead hI
  have hAB (j : J) (i : Bool × Bool) : e (A j i) ≠ e (B j i) :=
    e.injective.ne (flagged_pair_ne (a j) (b j) j (L j) (S j) (hab j) i)
  let νf : ((Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun H =>
    ∫ g, ∫ σ, H σ
      ∂(Measure.pi fun _ : Fin (Fintype.card Q) => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  have havg (H : (Q → Fin (N + 1) → ℤˣ) → ℝ) :
      ν H = νf (fun σ => H (fun r => σ (e r))) := by
    dsimp only [ν, νf]
    apply integral_congr_ae (ae_of_all _ fun g => ?_)
    exact integral_pi_comp_equiv (μ := Measure.count.tilted (Esk g)) e H
  obtain ⟨hadd, hsmul, hmono, -⟩ := sk_replica_avg_calculus N (Fintype.card Q)
    β h νf (fun _ => rfl)
  let Λ : ((Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) → ℝ) →ₗ[ℝ] ℝ :=
    ⟨⟨νf, hadd⟩, hsmul⟩
  have hU (j : J) (σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) :
      U j (fun r => σ (e r)) = ∑ i : Bool × Bool, c j i * ((N + 1 : ℝ)⁻¹ *
        ((fun v => (σ (e (A j i)) v : ℝ)) ⬝ᵥ
          fun v => (σ (e (B j i)) v : ℝ)) - q) := by
    symm
    simpa only [dotProduct] using Finset.sum_centered_pairs_eq_fresh_overlap
      (fun (s : Fin (N + 1) → ℤˣ) (v : Fin (N + 1)) => (s v : ℝ))
      (fun r => σ (e r)) (a j) (b j) j (L j) (S j) (N + 1 : ℝ)⁻¹ q
  have hV (j : J) (σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) :
      V j (fun r v => σ (e r) v.castSucc) =
        ∑ i : Bool × Bool, c j i * ((N + 1 : ℝ)⁻¹ *
          ((fun v : Fin N => (σ (e (A j i)) v.castSucc : ℝ)) ⬝ᵥ
            fun v : Fin N => (σ (e (B j i)) v.castSucc : ℝ)) - q) := by
    symm
    simpa only [dotProduct] using Finset.sum_centered_pairs_eq_fresh_overlap
      (fun (s : Fin N → ℤˣ) (v : Fin N) => (s v : ℝ))
      (fun r v => σ (e r) v.castSucc) (a j) (b j) j (L j) (S j) (N + 1 : ℝ)⁻¹ q
  have he (j : J) (σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) :
      ep j (fun r => σ (e r) (Fin.last N)) = ∑ i : Bool × Bool, c j i *
        ((σ (e (A j i)) (Fin.last N) : ℝ) * (σ (e (B j i)) (Fin.last N) : ℝ)) := by
    cases hL : L j <;> cases hS : S j <;>
      simp [ep, A, B, c, hL, hS, Fintype.sum_prod_type] <;> ring
  have hprod (H : J → ℝ) : (∏ j : base, H j) = ∏ j ∈ base, H j :=
    Finset.prod_coe_sort base H
  have hpe (u : base) (H : J → ℝ) :
      (∏ j ∈ (Finset.univ : Finset base).erase u, H j) = ∏ j ∈ base.erase (u : J), H j := by
    rw [Finset.univ_eq_attach]; exact Finset.prod_erase_attach H u
  let Uf : J → (Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) → ℝ :=
    fun j σ => U j (fun r => σ (e r))
  let Um : J → (Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) → ℝ :=
    fun j σ => V j (fun r v => σ (e r) v.castSucc)
  let ee : J → (Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) → ℝ :=
    fun j σ => ep j (fun r => σ (e r) (Fin.last N))
  let ξ : (Fin (Fintype.card Q) → ℤˣ) → ℝ := fun ε => ep p (fun r => ε (e r))
  have hξ (ε) : |ξ ε| ≤ 4 := by
    have hpair (c : Bool) (x y : ℤˣ) :
        |if c then (x : ℝ) - (y : ℝ) else (y : ℝ)| ≤ 2 := by
      cases c
      · exact (Int.abs_units_cast_le_one _).trans (by norm_num)
      · exact ((abs_sub _ _).trans
          (add_le_add (Int.abs_units_cast_le_one _) (Int.abs_units_cast_le_one _))).trans
            (by norm_num)
    dsimp only [ξ, ep]
    rw [abs_mul]
    exact (mul_le_mul (hpair _ _ _) (hpair _ _ _) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hs := hstep β h q hfix hb N (Fintype.card Q)
    (fun j : base => fun i => e (A j i)) (fun j : base => fun i => e (B j i))
    (fun j i => hAB j i) νf (fun _ => rfl)
    (fun j : base => Uf j) (fun j : base => Um j) (fun j : base => ee j)
    (fun j σ => hU j σ) (fun j σ => hV j σ) (fun j σ => he j σ) ξ hξ
  have hc := hcomp β h q hfix hb N (Fintype.card Q)
    (fun j i => e (A j i)) (fun j i => e (B j i)) hAB νf (fun _ => rfl)
    Uf Um ee hU hV he (fun _ => 1) (fun _ => by norm_num)
  have hd := hdel β h q hfix hb N (Fintype.card Q)
    (fun j : del => fun i => e (A j i)) (fun j : del => fun i => e (B j i))
    (fun j i => hAB j i) νf (fun _ => rfl)
    (fun j : del => Uf j) (fun j : del => Um j) (fun j : del => ee j)
    (fun j σ => hU j σ) (fun j σ => hV j σ) (fun j σ => he j σ)
    (fun _ => 1) (fun _ => by norm_num)
  let d : ℝ := ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2)
  let F : ℝ := ν (fun σ => ∏ j, U j σ)
  let Fm : ℝ := ν (fun σ => ∏ j, V j (fun r v => σ r v.castSucc))
  let D : ℝ := ν (fun σ => ∏ j ∈ del, U j σ)
  let Dm : ℝ := ν (fun σ => ∏ j ∈ del, V j (fun r v => σ r v.castSucc))
  let Lead : ℝ := ν (fun σ => (∏ j ∈ base, V j (fun r v => σ r v.castSucc)) *
    ep p (fun r => σ r (Fin.last N)))
  let I : ℝ := (N + 1 : ℝ)⁻¹ * ∑ u ∈ base,
    ν (fun σ => (∏ j ∈ base.erase u, V j (fun r v => σ r v.castSucc)) *
      (ep p (fun r => σ r (Fin.last N)) * ep u (fun r => σ r (Fin.last N))))
  let w : ℝ := (a₂ / (N + 1 : ℝ)) * (m : ℝ)
  have hdegree : Fintype.card base + 2 = Fintype.card J + 1 := by
    have hpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨p⟩
    simp only [Fintype.card_coe, base, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ]
    omega
  have hsite (σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) :
      (N + 1 : ℝ)⁻¹ * ∑ s : Fin (N + 1), ξ (fun r => σ r s) = Uf p σ := by
    simp only [ξ, ep, Uf, U, hp, ite_true, sub_zero]
  have hfull_fun :
      (fun σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ =>
        Uf p σ * ∏ j : base, Uf j σ) = (fun σ => ∏ j, Uf j σ) := by
    funext σ
    rw [hprod (fun j => Uf j σ)]
    exact Finset.mul_prod_erase Finset.univ (fun j => Uf j σ) (Finset.mem_univ p)
  have hlead_fun :
      (fun σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ =>
        ξ (fun r => σ r (Fin.last N)) * ∏ j : base, Um j σ) =
      (fun σ => (∏ j ∈ base, V j (fun r v => σ (e r) v.castSucc)) *
        ep p (fun r => σ (e r) (Fin.last N))) := by
    funext σ
    rw [hprod (fun j => Um j σ)]
    exact mul_comm _ _
  have hpair_fun (u : base) :
      (fun σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ =>
        ξ (fun r => σ r (Fin.last N)) *
          (ee u σ * ∏ j ∈ (Finset.univ : Finset base).erase u, Um j σ)) =
      (fun σ => (∏ j ∈ base.erase (u : J), V j (fun r v => σ (e r) v.castSucc)) *
        (ep p (fun r => σ (e r) (Fin.last N)) *
          ep u (fun r => σ (e r) (Fin.last N)))) := by
    funext σ
    dsimp only [ξ, ee]
    rw [hpe u (fun j => Um j σ)]
    ring
  simp_rw [hsite] at hs
  rw [hfull_fun, hlead_fun, hdegree] at hs
  simp_rw [hpair_fun] at hs
  have hs' : |F - (Lead + I)| ≤ C₀ / d := by
    dsimp only [F, Lead, I, d]
    rw [← Finset.sum_coe_sort base]
    simp_rw [havg]
    exact hs
  have hf' : |Lead - (β ^ 2 * a₁ * Fm + X)| ≤ C₁ / d := hLead
  have ht' : |I - w * Dm| ≤ C₂ / d := hI
  have hc' : |F - Fm| ≤ C₃ / d := by
    dsimp only [F, Fm]
    rw [havg, havg]
    change |Λ (fun σ => ∏ j, Uf j σ) - Λ (fun σ => ∏ j, Um j σ)| ≤ _
    rw [← map_sub]
    refine (Λ.abs_apply_le_apply_abs hmono _).trans ?_
    simpa only [one_mul, Pi.sub_apply, Λ, LinearMap.coe_mk, AddHom.coe_mk, d] using hc
  have hdfun :
      (fun σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ =>
        ∏ j : del, Uf j σ) = (fun σ => ∏ j ∈ del, U j (fun r => σ (e r))) := by
    funext σ
    exact Finset.prod_coe_sort del (fun j => Uf j σ)
  have hdmfun :
      (fun σ : Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ =>
        ∏ j : del, Um j σ) =
      (fun σ => ∏ j ∈ del, V j (fun r v => σ (e r) v.castSucc)) := by
    funext σ
    exact Finset.prod_coe_sort del (fun j => Um j σ)
  have hd' : |D - Dm| ≤
      C₄ / ((N : ℝ) + 1) ^ (((del.card + 1 : ℕ) : ℝ) / 2) := by
    dsimp only [D, Dm]
    rw [havg, havg, ← hdfun, ← hdmfun]
    change |Λ (fun σ => ∏ j : del, Uf j σ) -
      Λ (fun σ => ∏ j : del, Um j σ)| ≤ _
    rw [← map_sub]
    refine (Λ.abs_apply_le_apply_abs hmono _).trans ?_
    simpa only [one_mul, Pi.sub_apply, Fintype.card_coe, Λ, LinearMap.coe_mk,
      AddHom.coe_mk] using hd
  have hcoef : |β ^ 2 * a₁ * (Fm - F)| ≤ 3 * β₀ ^ 2 * C₃ / d := by
    have hβa : β ^ 2 * |a₁| ≤ 3 * β₀ ^ 2 := by
      calc β ^ 2 * |a₁| ≤ β₀ ^ 2 * 3 := mul_le_mul hb ha₁ (abs_nonneg _) (sq_nonneg β₀)
        _ = 3 * β₀ ^ 2 := mul_comm _ _
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β), abs_sub_comm]
    exact (mul_le_mul hβa hc' (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hw : |w * (Dm - D)| ≤ |a₂| * (m : ℝ) * C₄ / d := by
    by_cases hz : m = 0
    · simp only [w, hz, Nat.cast_zero, mul_zero, zero_mul, abs_zero, zero_div, le_refl]
    have hu : u₀ ∈ base := Finset.mem_erase.mpr ⟨hu₀ hz, Finset.mem_univ u₀⟩
    have hnat : Fintype.card J = del.card + 2 := by
      have hbcard : base.card = Fintype.card J - 1 := by
        simp only [base, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
      have hdcard : del.card = base.card - 1 := Finset.card_erase_of_mem hu
      have hbpos : 0 < base.card := Finset.card_pos.mpr ⟨u₀, hu⟩
      omega
    have hdscale : d = (N + 1 : ℝ) *
        ((N : ℝ) + 1) ^ (((del.card + 1 : ℕ) : ℝ) / 2) := by
      dsimp only [d]
      have hexp : ((Fintype.card J + 1 : ℕ) : ℝ) / 2 =
          1 + ((del.card + 1 : ℕ) : ℝ) / 2 := by rw [hnat]; push_cast; ring
      rw [hexp, Real.rpow_add (by positivity), Real.rpow_one]
    have hwp : |w| = |a₂| * (m : ℝ) / (N + 1 : ℝ) := by
      dsimp only [w]
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N + 1),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
      ring
    rw [abs_mul, hwp, abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left hd' (by positivity)).trans_eq ?_
    rw [hdscale, div_mul_div_comm]
  have hwu : |w * (Dm - D)| ≤ (m : ℝ) * C₄ / d := by
    refine hw.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hc0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha₂ hc0) hC₄.le
  change |(1 - β ^ 2 * a₁) * F - w * D - X| ≤ _
  calc
    _ = |(((F - (Lead + I)) + (Lead - (β ^ 2 * a₁ * Fm + X))) + (I - w * Dm) +
        β ^ 2 * a₁ * (Fm - F)) + w * (Dm - D)| := congrArg abs (by ring)
    _ ≤ |F - (Lead + I)| + |Lead - (β ^ 2 * a₁ * Fm + X)| + |I - w * Dm| +
        |β ^ 2 * a₁ * (Fm - F)| + |w * (Dm - D)| :=
      (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left
        ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)) _)
    _ ≤ C₀ / d + C₁ / d + C₂ / d + 3 * β₀ ^ 2 * C₃ / d + (m : ℝ) * C₄ / d :=
      add_le_add (add_le_add (add_le_add (add_le_add hs' hf') ht') hcoef) hwu
    _ = _ := by ring

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleFeedback
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleTermI
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTRecurrence

/-!
# The single-factor recurrence with the term II, Eqs. (1.316)-(1.320)

Combine the last-site expansion, the single-factor feedback (1.317), the multiplicity count
(1.316) and the truncated-to-full comparison. The term II (1.318) is kept explicit; its
evaluation (1.319) is the content of the next step.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Eq. (1.320) before the evaluation of the term II.** The selected factor `p` is a single
factor; the multiplicity counts the other singles with the same label. The identity holds up to
`C/(N+1)^((card J + 1)/2)`, with `C` chosen before the model parameters and the site count. -/
theorem sk_cavity_fresh_single_recurrence_uniform (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1)
    {R J : Type*} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (hLS : ∀ j, S j = true → L j = true) (p : J) (hLp : L p = true)
    (hSp : S p = false) (a b : J → R) (hab : ∀ j, L j = true → S j = true → a j ≠ b j)
    (u₀ : J)
    (href : ((Finset.univ.filter fun u =>
        L u = true ∧ S u = false ∧ a u = a p).erase p).Nonempty →
      u₀ ∈ (Finset.univ.filter fun u =>
        L u = true ∧ S u = false ∧ a u = a p).erase p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (∫ t : ℝ, Real.tanh (β * Real.sqrt q * t + h) ^ 2 ∂gaussianReal 0 1 = q) →
      β ^ 2 ≤ β₀ ^ 2 → ∀ N : ℕ,
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ := skReplicaOverlapStat% (N + 1) N q L S a b
    let V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ := skReplicaOverlapStat% N N q L S a b
    let ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun f =>
      ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    let ν₂ : ((Option (Option (R ⊕ (J ⊕ J))) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun f =>
      ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : Option (Option (R ⊕ (J ⊕ J))) => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    let qh : ℝ := ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1
    let Jf : Option (Option (R ⊕ (J ⊕ J))) → Option (Option (R ⊕ (J ⊕ J))) → ℝ := fun x y =>
      ν₂ (fun σ => (∏ j ∈ Finset.univ.erase p, V j (fun r v => σ (some (some r)) v.castSucc)) *
        ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (σ x v.castSucc : ℝ)) ⬝ᵥ
          fun v : Fin N => (σ y v.castSucc : ℝ)) - q))
    let II : ℝ := ∑ l ∈ Finset.univ.filter (fun l : R ⊕ (J ⊕ J) =>
            l ≠ .inl (a p) ∧ l ≠ .inr (.inl p) ∧ l ≠ .inr (.inr p)),
          (Jf (some (some (.inl (a p)))) (some (some l)) -
            Jf (some (some (.inr (.inl p)))) (some (some l)) -
            (Jf (some (some (.inl (a p)))) (some none) -
              Jf (some (some (.inr (.inl p)))) (some none)))
    let cls : Finset J := Finset.univ.filter fun u =>
      L u = true ∧ S u = false ∧ a u = a p
    |(1 - β ^ 2 * (1 - 4 * q + 3 * qh)) * ν (fun σ => ∏ j, U j σ) -
      ((q - qh) / (N + 1 : ℝ)) * ((cls.card - 1 : ℕ) : ℝ) *
        ν (fun σ => ∏ j ∈ (Finset.univ.erase p).erase u₀, U j σ) -
      β ^ 2 * (q - qh) * II| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, hfeed⟩ := sk_cavity_fresh_single_feedback_uniform β₀ hβ₀ L S p hLp hSp a b hab
  obtain ⟨C₂, hC₂, hterm⟩ := sk_cavity_single_term_I_multiplicity β₀ hβ₀
    (R := R) L S hLS p hLp hSp
  have hpcls : p ∈ Finset.univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p :=
    Finset.mem_filter.2 ⟨Finset.mem_univ p, hLp, hSp, rfl⟩
  obtain ⟨C, hC, hrec⟩ := sk_cavity_fresh_recurrence_of_leading_of_term_I β₀ hβ₀ L S p
    (by rw [hLp, Bool.true_or]) a b hab u₀
    ((Finset.univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p).card - 1)
    fun hm => Finset.ne_of_mem_erase (href (Finset.card_pos.1
      (by rw [Finset.card_erase_of_mem hpcls]; exact Nat.pos_of_ne_zero hm)))
  refine ⟨C + C₁ + C₂, by positivity, ?_⟩
  intro β h q hfix hb N Esk U V ν ν₂ qh Jf II cls
  let Q := R ⊕ (J ⊕ J)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let base : Finset J := Finset.univ.erase p
  let νf : ((Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun H =>
    ∫ g, ∫ σ, H σ
      ∂(Measure.pi fun _ : Fin (Fintype.card Q) => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  have havg (H : (Q → Fin (N + 1) → ℤˣ) → ℝ) :
      ν H = νf (fun σ => H (fun r => σ (e r))) := by
    dsimp only [ν, νf]
    apply integral_congr_ae (ae_of_all _ fun g => ?_)
    exact integral_pi_comp_equiv (μ := Measure.count.tilted (Esk g)) e H
  obtain ⟨hadd, hsmul, -, -⟩ := sk_replica_avg_calculus N (Fintype.card Q)
    β h νf (fun _ => rfl)
  let Λ : ((Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) → ℝ) →ₗ[ℝ] ℝ :=
    ⟨⟨νf, hadd⟩, hsmul⟩
  let Fm : ℝ := ν (fun σ => ∏ j, V j (fun r v => σ r v.castSucc))
  have hmarg (x y : Q) : Jf (some (some x)) (some (some y)) =
      ν (fun σ => (∏ j ∈ base, V j (fun r v => σ r v.castSucc)) *
        ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (σ x v.castSucc : ℝ)) ⬝ᵥ
          fun v : Fin N => (σ y v.castSucc : ℝ)) - q)) := by
    dsimp only [Jf, ν₂, ν]
    apply integral_congr_ae (ae_of_all _ fun g => ?_)
    exact integral_pi_comp_injective _ ((Option.some_injective _).comp (Option.some_injective _))
      (fun ρ : Q → Fin (N + 1) → ℤˣ => (∏ j ∈ base, V j (fun r v => ρ r v.castSucc)) *
        ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (ρ x v.castSucc : ℝ)) ⬝ᵥ
          fun v : Fin N => (ρ y v.castSucc : ℝ)) - q))
      (measurable_of_finite _).aestronglyMeasurable
  have hVp (ρ : Q → Fin N → ℤˣ) : V p ρ =
      ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (ρ (.inl (a p)) v : ℝ)) ⬝ᵥ
        fun v : Fin N => (ρ (.inr (.inr p)) v : ℝ)) - q) -
      ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (ρ (.inr (.inl p)) v : ℝ)) ⬝ᵥ
        fun v : Fin N => (ρ (.inr (.inr p)) v : ℝ)) - q) := by
    simp only [V, hLp, hSp, ite_true, Bool.true_or, sub_zero, Bool.false_eq_true, ite_false,
      dotProduct, sub_mul, Finset.sum_sub_distrib, mul_sub]
    ring
  have hJdiff : Jf (some (some (.inl (a p)))) (some (some (.inr (.inr p)))) -
      Jf (some (some (.inr (.inl p)))) (some (some (.inr (.inr p)))) = Fm := by
    rw [hmarg, hmarg]
    dsimp only [Fm]
    rw [havg, havg, havg]
    change Λ _ - Λ _ = Λ _
    rw [← map_sub]
    congr 1
    funext σ
    have hpr : (∏ j, V j (fun r v => σ (e r) v.castSucc)) =
        (∏ j ∈ base, V j (fun r v => σ (e r) v.castSucc)) *
          V p (fun r v => σ (e r) v.castSucc) := by
      rw [mul_comm]
      exact (Finset.mul_prod_erase Finset.univ (fun j => V j (fun r v => σ (e r) v.castSucc))
        (Finset.mem_univ p)).symm
    simp only [Pi.sub_apply]
    rw [hpr, hVp (fun r v => σ (e r) v.castSucc)]
    ring
  refine hrec β h q hfix hb N (abs_one_sub_four_mul_add_three_mul_le hfix)
    (abs_sub_integral_tanh_fourth_le_one_of_fixedPoint hfix) ?_
    (hterm β h q hfix hb N a b hab u₀ href)
  change |_ - (β ^ 2 * (1 - 4 * q + 3 * qh) * Fm + β ^ 2 * (q - qh) * II)| ≤ _
  rw [← hJdiff]
  exact hfeed β h q hfix hb N

end SpinGlasses

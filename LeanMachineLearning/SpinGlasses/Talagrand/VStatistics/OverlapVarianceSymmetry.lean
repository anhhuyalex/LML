/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteReplicaTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FieldSiteSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase

/-!
# Section 5.5, second part: site symmetry and the bridge to the original model

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of (5.83).

* `integral_overlap_sq_smartPath_eq_gibbs`: at `t = 1` the smart-path overlap variance
  `𝔼₂⟨(R₁₂ - q)²⟩` is `GibbsOverlapVar[N, M, u, q]`, the overlap variance of the original Gibbs
  measure (terminal identity of Section 5.4);
* `sq_units_mul_cast`: the product of two signs has square `1`;
* `integral_integral_overlap_sq_le_two_div_add`: the combinatorial form of (5.84) for an abstract
  site-symmetric family of two-replica laws;
* `overlap_sq_le_two_div_add`: (5.84), `ν((R₁₂ - q)²) ≤ 2/(N+1) + ν((ε₁ε₂ - q)(R⁻₁₂ - q))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **Bridge: smart path at `t = 1` is the original model.**  For symmetric `u`,
`𝔼₂⟨(R₁₂ - q)²⟩` at `t = 1` (any `v`) equals `GibbsOverlapVar`.
Proof: `integral_integral_pi_pairFieldEnergy_one_eq` with `F = (overlap - q)²`; the identity
`∑_{i : Fin (N+1)} (snoc s a) i * (snoc s' a') i = ∑_{i : Fin N} s i s' i + a a'` is
`Fin.sum_univ_castSucc` with `Fin.snoc_castSucc`, `Fin.snoc_last`. -/
theorem integral_overlap_sq_smartPath_eq_gibbs {u : ℝ → ℝ → ℝ} (hu : ∀ x y, u x y = u y x)
    (N M : ℕ) (v : ℝ≥0) (q : ℝ) :
    𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v] = GibbsOverlapVar[N, M, u, q] := by
  have h := integral_integral_pi_pairFieldEnergy_one_eq (N := N) (M := M) (R := Fin 2)
    (1 / ((N : ℝ) + 1)) hu v
    (fun σ => ((∑ i, (((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2)
  dsimp only at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  · rfl

/-- The product of two signs is `±1`: its square is `1`. -/
theorem sq_units_mul_cast (x y : ℤˣ) :
    ((((x : ℤ) : ℝ)) * (((y : ℤ) : ℝ))) ^ 2 = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    norm_num

/-- **(5.84), combinatorial form.**  Let `κ ω` be a family of probability laws of two replicas of
`N + 1` signs, whose disorder average is invariant under every common permutation of the sites and
whose replica averages are integrable in `ω`.  Then for `|q| ≤ 1`
`ν((R₁₂ - q)²) ≤ 2/(N+1) + ν((ε₁ε₂ - q)(R⁻₁₂ - q))`, `ε` the last spin and `R⁻₁₂` the overlap of
the first `N` spins divided by `N + 1`.  Proof: summing the site-swap invariance over the sites
gives `ν((R₁₂ - q)²) = ν((ε₁ε₂ - q)(R₁₂ - q))`; then `R₁₂ = R⁻₁₂ + ε₁ε₂/(N+1)` and
`(ε₁ε₂ - q) ε₁ε₂ = 1 - q ε₁ε₂ ≤ 2`. -/
theorem integral_integral_overlap_sq_le_two_div_add {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (κ : Ω → Measure (Fin 2 → Fin (N + 1) → ℤˣ))
    [∀ ω, IsProbabilityMeasure (κ ω)]
    (hsym : ∀ (pm : Equiv.Perm (Fin (N + 1))) (Θ : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ),
      ∫ ω, ∫ σ, Θ (fun r i => σ r (pm i)) ∂κ ω ∂P = ∫ ω, ∫ σ, Θ σ ∂κ ω ∂P)
    (hint : ∀ Θ : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, Integrable (fun ω => ∫ σ, Θ σ ∂κ ω) P)
    {q : ℝ} (hq : |q| ≤ 1) :
    ∫ ω, ∫ σ, ((∑ i, (((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2
        ∂κ ω ∂P ≤
      2 / ((N : ℝ) + 1) +
        ∫ ω, ∫ σ, ((((σ 0 (Fin.last N) : ℤˣ) : ℤ) : ℝ) * (((σ 1 (Fin.last N) : ℤˣ) : ℤ) : ℝ) - q) *
          ((∑ i : Fin N, (((σ 0 i.castSucc : ℤˣ) : ℤ) : ℝ) * (((σ 1 i.castSucc : ℤˣ) : ℤ) : ℝ)) /
            ((N : ℝ) + 1) - q) ∂κ ω ∂P := by
  have hm : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨ν, hν⟩ : ∃ ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ,
      ∀ Φ, ν Φ = ∫ ω, ∫ σ, Φ σ ∂κ ω ∂P := ⟨fun Φ => ∫ ω, ∫ σ, Φ σ ∂κ ω ∂P, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, ∀ σ,
      T σ = ∑ i, (((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Fin (N + 1) → (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, ∀ i σ,
      Θ i σ = ((((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ) - q) *
        (T σ / ((N : ℝ) + 1) - q) := ⟨fun i σ => _, fun _ _ => rfl⟩
  have hsite (i : Fin (N + 1)) : ν (Θ i) = ν (Θ (Fin.last N)) := by
    have h := hsym (Equiv.swap i (Fin.last N)) (Θ (Fin.last N))
    have hpt (σ : Fin 2 → Fin (N + 1) → ℤˣ) :
        Θ (Fin.last N) (fun r j => σ r (Equiv.swap i (Fin.last N) j)) = Θ i σ := by
      have hTσ : T (fun r j => σ r (Equiv.swap i (Fin.last N) j)) = T σ := by
        rw [hT, hT]
        exact Equiv.sum_comp (Equiv.swap i (Fin.last N))
          (fun j => (((σ 0 j : ℤˣ) : ℤ) : ℝ) * (((σ 1 j : ℤˣ) : ℤ) : ℝ))
      rw [hΘ, hΘ, hTσ, Equiv.swap_apply_right]
    simp_rw [hpt] at h
    rw [hν, hν]
    exact h
  have hsum : ν (fun σ => ∑ i, Θ i σ) = ∑ i, ν (Θ i) := by
    simp_rw [hν]
    exact integral_integral_finset_sum P κ Finset.univ (fun i σ => Θ i σ)
      (fun _ _ _ => Integrable.of_finite) (fun i _ => hint (Θ i))
  have hpt (σ : Fin 2 → Fin (N + 1) → ℤˣ) :
      ∑ i, Θ i σ = ((N : ℝ) + 1) * ((T σ / ((N : ℝ) + 1) - q) ^ 2) := by
    simp_rw [hΘ]
    rw [← Finset.sum_mul]
    have hsum_i : (∑ i : Fin (N + 1),
        ((((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ) - q)) =
        T σ - ((N : ℝ) + 1) * q := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hT]
      push_cast; ring
    rw [hsum_i]
    field_simp
  have hlhs : ν (fun σ => ∑ i, Θ i σ) =
      ((N : ℝ) + 1) * ν (fun σ => (T σ / ((N : ℝ) + 1) - q) ^ 2) := by
    simp_rw [hν, hpt, integral_const_mul]
  have hrhs : ∑ i : Fin (N + 1), ν (Θ i) = ((N : ℝ) + 1) * ν (Θ (Fin.last N)) := by
    simp_rw [hsite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hlhs, hrhs] at hsum
  have hmain : ν (fun σ => (T σ / ((N : ℝ) + 1) - q) ^ 2) = ν (Θ (Fin.last N)) :=
    mul_left_cancel₀ hm.ne' hsum
  obtain ⟨G, hG⟩ : ∃ G : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, ∀ σ,
      G σ = ((((σ 0 (Fin.last N) : ℤˣ) : ℤ) : ℝ) * (((σ 1 (Fin.last N) : ℤˣ) : ℤ) : ℝ) - q) *
        ((∑ i : Fin N, (((σ 0 i.castSucc : ℤˣ) : ℤ) : ℝ) * (((σ 1 i.castSucc : ℤˣ) : ℤ) : ℝ)) /
          ((N : ℝ) + 1) - q) := ⟨fun σ => _, fun _ => rfl⟩
  have hbound (σ : Fin 2 → Fin (N + 1) → ℤˣ) : Θ (Fin.last N) σ ≤ G σ + 2 / ((N : ℝ) + 1) := by
    have ha := sq_units_mul_cast (σ 0 (Fin.last N)) (σ 1 (Fin.last N))
    rw [hΘ, hG, hT, Fin.sum_univ_castSucc]
    generalize ((((σ 0 (Fin.last N) : ℤˣ) : ℤ) : ℝ) * (((σ 1 (Fin.last N) : ℤˣ) : ℤ) : ℝ)) = a
      at ha ⊢
    generalize (∑ i : Fin N, (((σ 0 i.castSucc : ℤˣ) : ℤ) : ℝ) *
      (((σ 1 i.castSucc : ℤˣ) : ℤ) : ℝ)) = S
    have ha1 : |a| ≤ 1 := by
      have : |a| ^ 2 ≤ 1 := by rw [sq_abs]; exact ha.le
      nlinarith [abs_nonneg a]
    have hqa : -1 ≤ q * a := by
      have := abs_le.1 (show |q * a| ≤ 1 by
        rw [abs_mul]; nlinarith [abs_nonneg q, abs_nonneg a])
      exact this.1
    have h2 : (a - q) * a ≤ 2 := by nlinarith
    have key : (a - q) * ((S + a) / ((N : ℝ) + 1) - q) =
        (a - q) * (S / ((N : ℝ) + 1) - q) + (a - q) * a / ((N : ℝ) + 1) := by
      field_simp
      ring
    rw [key, add_le_add_iff_left]
    exact div_le_div_of_nonneg_right h2 hm.le
  have hin (ω : Ω) : ∫ σ, Θ (Fin.last N) σ ∂κ ω ≤ (∫ σ, G σ ∂κ ω) + 2 / ((N : ℝ) + 1) := by
    calc ∫ σ, Θ (Fin.last N) σ ∂κ ω ≤ ∫ σ, (G σ + 2 / ((N : ℝ) + 1)) ∂κ ω :=
          integral_mono Integrable.of_finite Integrable.of_finite hbound
      _ = _ := by
          rw [integral_add Integrable.of_finite (integrable_const _), integral_const]
          simp
  have hout : ∫ ω, ∫ σ, Θ (Fin.last N) σ ∂κ ω ∂P ≤
      ∫ ω, ((∫ σ, G σ ∂κ ω) + 2 / ((N : ℝ) + 1)) ∂P :=
    integral_mono (hint _) ((hint G).add (integrable_const _)) hin
  rw [integral_add (hint G) (integrable_const _), integral_const] at hout
  have hfin : ν (fun σ => (T σ / ((N : ℝ) + 1) - q) ^ 2) ≤ 2 / ((N : ℝ) + 1) + ν G := by
    rw [hmain, hν, hν]
    simpa [add_comm] using hout
  simp_rw [hν, hT, hG] at hfin
  exact hfin


/-- **Site symmetry (5.84).**  For a symmetric measurable `u` and `|q| ≤ 1`, at the end `t = 1` of
the smart path
`ν((R₁₂ - q)²) ≤ 2/(N+1) + ν((ε₁ε₂ - q)(R⁻₁₂ - q))`.
Proof: by the terminal identity `integral_integral_pi_pairFieldEnergy_one_eq` pass to the Gibbs
law on `Fin (N+1) → ℤˣ`, which is invariant under permutations of the sites
(`integral_integral_pi_count_tilted_field_comp_perm`), so
`ν((R₁₂-q)²) = ν((ε₁ε₂-q)(R₁₂-q))` (`integral_integral_overlap_sq_le_two_div_add`); then
`R₁₂ - q = (R⁻₁₂ - q) + ε₁ε₂/(N+1)` and `|(ε₁ε₂ - q) ε₁ε₂| ≤ 2`. -/
theorem overlap_sq_le_two_div_add {u : ℝ → ℝ → ℝ} (hu : ∀ x y, u x y = u y x)
    (hum : Measurable (uncurry u)) (N M : ℕ) (v : ℝ≥0) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v] ≤
      2 / ((N : ℝ) + 1) +
        𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q]⟩[ω, σ; Fin 2,
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v] := by
  rw [integral_overlap_sq_smartPath_eq_gibbs hu N M v q]
  have h := integral_integral_pi_pairFieldEnergy_one_eq (N := N) (M := M) (R := Fin 2)
    (1 / ((N : ℝ) + 1)) hu v
    (fun σ => (((((σ 0 (Fin.last N) : ℤˣ) : ℤ) : ℝ) * (((σ 1 (Fin.last N) : ℤˣ) : ℤ) : ℝ)) - q) *
      ((∑ i : Fin N, (((σ 0 i.castSucc : ℤˣ) : ℤ) : ℝ) * (((σ 1 i.castSucc : ℤˣ) : ℤ) : ℝ)) /
        ((N : ℝ) + 1) - q))
  dsimp only at h
  obtain ⟨V, hV⟩ : ∃ V : (Fin M → ℝ) → ℝ, ∀ S, V S = 1 / ((N : ℝ) + 1) *
      ∑ p : Fin M × Fin M with Prod.fst p < Prod.snd p, u (S (Prod.fst p)) (S (Prod.snd p)) :=
    ⟨fun S => _, fun _ => rfl⟩
  have hVm : Measurable V := by
    have hp (p : Fin M × Fin M) : Measurable fun S : Fin M → ℝ => u (S p.1) (S p.2) :=
      (hum.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)) :
        Measurable fun S : Fin M → ℝ => uncurry u (S p.1, S p.2))
    rw [show V = _ from funext hV]
    exact (Finset.measurable_sum _ fun p _ => hp p).const_mul _
  have hsym := integral_integral_pi_count_tilted_field_comp_perm (κ := Fin M)
    (ι := Fin (N + 1)) (R := Fin 2) (F := ℝ)
    (Real.sqrt (N + 1 : ℕ))⁻¹ V
  have hint := fun Θ : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ =>
    integrable_integral_pi_count_tilted_det (R := Fin 2) (P := Measure.pi fun _ : Fin M =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (g := fun (τ : Fin (N + 1) → ℤˣ) (g : Fin M → Fin (N + 1) → ℝ) =>
        V fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))
      (fun τ => (hVm.comp (by fun_prop)).aemeasurable) Θ
  simp_rw [hV] at hsym hint
  refine (integral_integral_overlap_sq_le_two_div_add _ hsym hint
    (abs_le.2 ⟨by linarith [hq.1], hq.2⟩)).trans_eq (congrArg _ (h.symm.trans ?_))
  refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

end SpinGlasses

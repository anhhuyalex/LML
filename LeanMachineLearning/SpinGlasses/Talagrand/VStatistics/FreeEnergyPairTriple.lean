/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPairDelta
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationZero
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedBlockPerturbation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSumSplit

/-!
# Section 5.5: one decoupled triple of the pair product (5.102)

The pair product `E⟨c³ ∑_{k₁} ∑_{k₂ ≠ k₁} ∑_{k₃ ≠ k₁} w(θ¹_{k₁}, θ¹_{k₂}) w(θ²_{k₁}, θ²_{k₃})⟩`
of (5.101) is a sum of terms indexed by triples `(k₁, k₂, k₃)`. This file shows that every
term with `k₁, k₂, k₃` distinct is within `O(√c)` of `r* / α²`, where `α = c M` and
`r*` is the overlap constant (5.67) of the fixed point at density `α`.

The three sites are split off from the remaining `m = M - 3` along a decomposition
`φ : Fin m ⊕ Fin 3 ≃ Fin (m + 3)`. The pair energy splits as the energy of the old sites, the
decoupled field `∑_j ψ(θ_j)` of the three sites, and a perturbation `δ`. Replica averages under
the perturbed energy are compared with the decoupled ones, with the second moment of `δ`
controlled by (5.98) (`integral_integral_pairDelta_sq_le`). The decoupled average is
the two-cavity computation (5.74) together with (5.68).

## Main declarations

* `SpinGlasses.pairFieldEnergy_eq_block_add`: the pair energy along a block decomposition.
* `SpinGlasses.integral_integral_pi_tilted_three_sites_eq`: the decoupled main term `r* / α²`.
* `SpinGlasses.abs_integral_pairTriple_sub_le`: the estimate for one triple, constant
  `exp 44 (D⁴ + 4800 D)` times `√c`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **Splitting the pair energy along a block decomposition of the constraints.** If the `M`
constraints are relabelled by `φ : Fin m ⊕ Fin n ≃ Fin M`, the energy of a symmetric pair
potential is the energy of the first block, plus `c` times the sum of the cross interactions,
plus the energy of the second block. -/
theorem pairFieldEnergy_eq_block_add {m n M : ℕ} (c : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ∀ x y, u x y = u y x) (φ : Fin m ⊕ Fin n ≃ Fin M) (Y : Fin M → ℝ) :
    pairFieldEnergy c u Y = pairFieldEnergy c u (fun i : Fin m => Y (φ (Sum.inl i))) +
      c * ∑ i : Fin m, ∑ j : Fin n, u (Y (φ (Sum.inl i))) (Y (φ (Sum.inr j))) +
      pairFieldEnergy c u (fun j : Fin n => Y (φ (Sum.inr j))) := by
  have hsum (f : Fin M → Fin M → ℝ) :
      ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, f k₁ k₂ =
        ∑ x : Fin m ⊕ Fin n, ∑ y : Fin m ⊕ Fin n,
          if y = x then 0 else f (φ x) (φ y) := by
    rw [← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), ← Equiv.sum_comp φ]
    have h : ∀ y : Fin m ⊕ Fin n, (if y = x then (0 : ℝ) else f (φ x) (φ y)) =
        f (φ x) (φ y) - if y = x then f (φ x) (φ x) else 0 := fun y => by
      by_cases hy : y = x
      · simp [hy]
      · simp [hy]
    simp_rw [h]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ x]
    simp
  have hP (a b : ℕ) (Z : Fin a → ℝ) : pairFieldEnergy c u Z =
      c / 2 * ∑ i, ∑ j, if j = i then 0 else u (Z i) (Z j) := by
    rw [pairFieldEnergy_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    have h : ∀ y, (if y = i then (0 : ℝ) else u (Z i) (Z y)) =
        u (Z i) (Z y) - if y = i then u (Z i) (Z i) else 0 := fun y => by
      by_cases hy : y = i
      · simp [hy]
      · simp [hy]
    simp_rw [h]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i]
    simp
  rw [pairFieldEnergy_def, hsum]
  simp only [Fintype.sum_sum_type]
  rw [hP m n (fun i : Fin m => Y (φ (Sum.inl i))), hP n m (fun j : Fin n => Y (φ (Sum.inr j)))]
  simp only [reduceCtorEq, ite_false, Sum.inl.injEq, Sum.inr.injEq]
  have hsw : ∑ j : Fin n, ∑ i : Fin m, u (Y (φ (Sum.inr j))) (Y (φ (Sum.inl i))) =
      ∑ i : Fin m, ∑ j : Fin n, u (Y (φ (Sum.inl i))) (Y (φ (Sum.inr j))) := by
    rw [Finset.sum_comm]
    simp_rw [hu (Y (φ (Sum.inr _)))]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsw]
  ring

/-- **The decoupled main term of (5.102).** For three decoupled sites whose Gibbs law is the
product of the tilted laws with log-density `ψ(θ(z_j, ·))`, the average of the pair product of two
replicas is `r* / α²`, where `r*` is the overlap constant (5.67) of the fixed point `ψ` of density
`α`. This is the two-cavity computation together with `ψ' = α ∫∫ w(·, θ) d(tilted law)` (5.68). -/
theorem integral_integral_pi_tilted_three_sites_eq {u w w₁ : ℝ → ℝ → ℝ} {D α q : ℝ}
    (hu : PairPotential u w w₁ D) (hα : α ≠ 0) {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψ1 : ∀ y, |ψ y| ≤ 1)
    (hψ : ∀ y, ψ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u ψ y) :
    ∫ z : Fin 3 → ℝ, ∫ b : Fin 2 → Fin 3 → ℝ,
        w (√q * z 0 + √(1 - q) * b 0 0) (√q * z 1 + √(1 - q) * b 0 1) *
          w (√q * z 0 + √(1 - q) * b 1 0) (√q * z 2 + √(1 - q) * b 1 2)
      ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).tilted
          fun b : Fin 3 → ℝ => ∑ j, ψ (√q * z j + √(1 - q) * b j))
      ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 1) =
    (∫ z, (∫ ξ, deriv ψ (√q * z + √(1 - q) * ξ)
          ∂((gaussianReal 0 1).tilted fun ξ => ψ (√q * z + √(1 - q) * ξ))) ^ 2
        ∂(gaussianReal 0 1)) / α ^ 2 := by
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have h8 := integral_integral_pi_tilted_pi_two_cavity (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1) (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hθ hψm hψ1
    hu.measurable_partial hu.abs_partial_le (J := (Finset.univ : Finset (Fin 3)))
    (k₀ := 0) (k₁ := 1) (k₂ := 2) (r₁ := (0 : Fin 2)) (r₂ := 1) (Finset.mem_univ _)
    (Finset.mem_univ _) (Finset.mem_univ _) (by decide) (by decide) (by decide) (by decide)
  refine h8.trans ?_
  rw [eq_div_iff (pow_ne_zero 2 hα), ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← mul_pow, ← integral_mul_const]
  refine congrArg (· ^ 2) (integral_congr_ae (ae_of_all _ fun ξ => ?_))
  dsimp only
  rw [(hasDerivAt_of_tiltedFieldOperator_fixedPoint_pairPotential (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1) (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hu
    (fun x => hum.comp (measurable_id.prodMk measurable_const)) hθ hψm hψ _).deriv, mul_comm]


/-- **The `c D ≤ 1` consequences of the contraction condition.** -/
theorem mul_le_one_of_four_exp_mul_le {c D : ℝ} {m : ℕ} (hc0 : 0 ≤ c) (hD : 0 ≤ D)
    (hsmall : 4 * Real.exp 4 * (c * ((m + 3 : ℕ) : ℝ)) * D ≤ 1) :
    c * (m : ℝ) * D ≤ 1 ∧ c * D ≤ 1 := by
  have h1 : (1 : ℝ) ≤ 4 * Real.exp 4 := by
    have := Real.add_one_le_exp 4; linarith
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hcD : 0 ≤ c * D := mul_nonneg hc0 hD
  have e1 : c * (m : ℝ) * D ≤ 4 * Real.exp 4 * (c * ((m + 3 : ℕ) : ℝ)) * D := by
    push_cast
    have : c * (m : ℝ) * D ≤ c * ((m : ℝ) + 3) * D := by nlinarith
    nlinarith [mul_nonneg hcD hm]
  have e2 : c * D ≤ 4 * Real.exp 4 * (c * ((m + 3 : ℕ) : ℝ)) * D := by
    push_cast
    nlinarith [mul_nonneg hcD hm]
  exact ⟨e1.trans hsmall, e2.trans hsmall⟩

/-- **A single decoupled triple of (5.102).** Let three sites `k_j = φ (inr j)` be split off from
`m` other sites, `c = 1/(N+1)` and `c (m + 3) D` small. The average of
`w(θ¹_{k₀}, θ¹_{k₁}) w(θ²_{k₀}, θ²_{k₂})` for two replicas sharing `z` under the Gibbs law of
the pair energy differs from `r* / α²` (`α = c (m + 3)`, `r*` as in (5.67)) by at most
`K √c`, with `K` depending only on `D`. -/
theorem abs_integral_pairTriple_sub_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (hsymm : ∀ x y, u x y = u y x) {N m : ℕ} {c : ℝ}
    (hc : c = 1 / ((N : ℝ) + 1)) {q : ℝ}
    (hsmall : 4 * Real.exp 4 * (c * ((m + 3 : ℕ) : ℝ)) * D ≤ 1) (φ : Fin m ⊕ Fin 3 ≃ Fin (m + 3)) :
    |(∫ z : Fin (m + 3) → ℝ, ∫ τ : Fin 2 → Fin (m + 3) → ℝ,
        w (√q * z (φ (Sum.inr 0)) + √(1 - q) * τ 0 (φ (Sum.inr 0)))
          (√q * z (φ (Sum.inr 1)) + √(1 - q) * τ 0 (φ (Sum.inr 1))) *
        w (√q * z (φ (Sum.inr 0)) + √(1 - q) * τ 1 (φ (Sum.inr 0)))
          (√q * z (φ (Sum.inr 2)) + √(1 - q) * τ 1 (φ (Sum.inr 2)))
      ∂(Measure.pi fun _ : Fin 2 =>
        (Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1).tilted
          fun ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k))
      ∂(Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1)) -
      rStar[q, fieldFixedPoint u (c * ((m + 3 : ℕ) : ℝ)) q] / (c * ((m + 3 : ℕ) : ℝ)) ^ 2| ≤
      Real.exp 44 * (D ^ 4 + 4800 * D) * √c := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_le 0 0)
  have hc0 : 0 < c := by rw [hc]; positivity
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  have humx : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  have huc : ∀ x, Continuous (u x) := hu.continuous_snd
  have hα : 0 < c * ((m + 3 : ℕ) : ℝ) := by positivity
  obtain ⟨hψm, hψ1, hψfix⟩ := fieldFixedPoint_spec hu.abs_le humx huc hα.le hsmall q
  generalize fieldFixedPoint u (c * ((m + 3 : ℕ) : ℝ)) q = ψ at hψm hψ1 hψfix ⊢
  obtain ⟨hcm, hcD⟩ := mul_le_one_of_four_exp_mul_le hc0.le hD hsmall
  obtain ⟨T, hTdef⟩ : ∃ T : (Fin (m + 3) → ℝ) → (Fin m → ℝ) × (Fin 3 → ℝ),
      T = fun x => (fun i => x (φ (Sum.inl i)), fun j => x (φ (Sum.inr j))) := ⟨_, rfl⟩
  have hTmp : MeasurePreserving T (Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1)
      ((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 3 => gaussianReal 0 1)) :=
    hTdef ▸ measurePreserving_pi_sum_split φ (gaussianReal 0 1)
  have hT (x : Fin (m + 3) → ℝ) :
      T x = (fun i => x (φ (Sum.inl i)), fun j => x (φ (Sum.inr j))) := by rw [hTdef]
  -- the energies of the two blocks, and the perturbation
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ, ∀ z a,
      E₁ z a = pairFieldEnergy c u (fun i => √q * z i + √(1 - q) * a i) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ, ∀ z b,
      E₂ z b = ∑ j, ψ (√q * z j + √(1 - q) * b j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : (Fin m → ℝ) → (Fin 3 → ℝ) → (Fin m → ℝ) → (Fin 3 → ℝ) → ℝ,
      ∀ z₁ z₂ a b, δ z₁ z₂ a b =
        c * ∑ i : Fin m, ∑ j : Fin 3, u (√q * z₁ i + √(1 - q) * a i)
          (√q * z₂ j + √(1 - q) * b j) - ∑ j, ψ (√q * z₂ j + √(1 - q) * b j) +
        pairFieldEnergy c u (fun j => √q * z₂ j + √(1 - q) * b j) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (Fin 3 → ℝ) → (Fin 2 → Fin 3 → ℝ) → ℝ, ∀ z τ, G z τ =
      w (√q * z 0 + √(1 - q) * τ 0 0) (√q * z 1 + √(1 - q) * τ 0 1) *
        w (√q * z 0 + √(1 - q) * τ 1 0) (√q * z 2 + √(1 - q) * τ 1 2) :=
    ⟨_, fun _ _ => rfl⟩
  -- the energy splits
  have hsplit : ∀ z ξ : Fin (m + 3) → ℝ,
      pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k) =
        E₁ (T z).1 (T ξ).1 + E₂ (T z).2 (T ξ).2 + δ (T z).1 (T z).2 (T ξ).1 (T ξ).2 := by
    intro z ξ
    rw [pairFieldEnergy_eq_block_add c hsymm φ (fun k => √q * z k + √(1 - q) * ξ k)]
    simp only [hE₁, hE₂, hδ, hT]
    ring
  -- measurability and bounds
  have hθm : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
      fun i : Fin m => √q * p.1 i + √(1 - q) * p.2 i := by fun_prop
  have hE₁m : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) => E₁ p.1 p.2 := by
    have h := (measurable_pairFieldSum hum c (univ : Finset (Fin m))
      measurable_pi_apply).comp hθm
    convert h using 1
    funext p
    exact hE₁ p.1 p.2
  have hE₁b : ∀ z a, |E₁ z a| ≤ |c| / 2 * (m : ℝ) ^ 2 * D := fun z a => by
    rw [hE₁]
    simpa only [pairFieldEnergy_def, card_univ, Fintype.card_fin] using
      abs_pairFieldSum_le (c := c) hu.abs_le (univ : Finset (Fin m))
        (fun i => √q * z i + √(1 - q) * a i)
  have hE₂m : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => E₂ p.1 p.2 := by
    have : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => E₂ p.1 p.2) = fun p =>
        ∑ j, ψ (√q * p.1 j + √(1 - q) * p.2 j) := funext fun p => hE₂ p.1 p.2
    rw [this]
    exact Finset.measurable_sum _ fun j _ => hψm.comp (by fun_prop)
  have hE₂b : ∀ z b, |E₂ z b| ≤ 3 := fun z b => by
    rw [hE₂]
    simpa using Finset.abs_sum_le_card_mul_of_abs_le
      (fun j : Fin 3 => ψ (√q * z j + √(1 - q) * b j)) (C := 1) fun j => hψ1 _
  have hδm : Measurable fun x : ((Fin m → ℝ) × (Fin 3 → ℝ)) × ((Fin m → ℝ) × (Fin 3 → ℝ)) =>
      δ x.1.1 x.1.2 x.2.1 x.2.2 := by
    have : (fun x : ((Fin m → ℝ) × (Fin 3 → ℝ)) × ((Fin m → ℝ) × (Fin 3 → ℝ)) =>
        δ x.1.1 x.1.2 x.2.1 x.2.2) = fun x =>
        c * ∑ i : Fin m, ∑ j : Fin 3, u (√q * x.1.1 i + √(1 - q) * x.2.1 i)
          (√q * x.1.2 j + √(1 - q) * x.2.2 j) - ∑ j, ψ (√q * x.1.2 j + √(1 - q) * x.2.2 j) +
        pairFieldEnergy c u (fun j => √q * x.1.2 j + √(1 - q) * x.2.2 j) :=
      funext fun x => hδ _ _ _ _
    rw [this]
    refine (((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      hum.comp (f := fun x : ((Fin m → ℝ) × (Fin 3 → ℝ)) × ((Fin m → ℝ) × (Fin 3 → ℝ)) =>
        (√q * x.1.1 i + √(1 - q) * x.2.1 i, √q * x.1.2 j + √(1 - q) * x.2.2 j))
        (by fun_prop)).const_mul c).sub
      (Finset.measurable_sum _ fun j _ => hψm.comp
        (f := fun x : ((Fin m → ℝ) × (Fin 3 → ℝ)) × ((Fin m → ℝ) × (Fin 3 → ℝ)) =>
          √q * x.1.2 j + √(1 - q) * x.2.2 j) (by fun_prop))).add ?_
    exact (measurable_pairFieldSum hum c (univ : Finset (Fin 3)) measurable_pi_apply).comp
      (f := fun x : ((Fin m → ℝ) × (Fin 3 → ℝ)) × ((Fin m → ℝ) × (Fin 3 → ℝ)) =>
        fun j : Fin 3 => √q * x.1.2 j + √(1 - q) * x.2.2 j) (by fun_prop)
  have hδb : ∀ z₁ z₂ a b, |δ z₁ z₂ a b| ≤ 11 := fun z₁ z₂ a b => by
    rw [hδ]
    refine (abs_pairDelta_le hu.abs_le hc0.le hψ1 (fun i => √q * z₁ i + √(1 - q) * a i)
      (fun j => √q * z₂ j + √(1 - q) * b j)).trans ?_
    nlinarith
  have hGm : Measurable fun p : (Fin 3 → ℝ) × (Fin 2 → Fin 3 → ℝ) => G p.1 p.2 := by
    have : (fun p : (Fin 3 → ℝ) × (Fin 2 → Fin 3 → ℝ) => G p.1 p.2) = fun p =>
        w (√q * p.1 0 + √(1 - q) * p.2 0 0) (√q * p.1 1 + √(1 - q) * p.2 0 1) *
          w (√q * p.1 0 + √(1 - q) * p.2 1 0) (√q * p.1 2 + √(1 - q) * p.2 1 2) :=
      funext fun p => hG _ _
    rw [this]
    exact (hu.measurable_partial.comp (f := fun p : (Fin 3 → ℝ) × (Fin 2 → Fin 3 → ℝ) =>
        (√q * p.1 0 + √(1 - q) * p.2 0 0, √q * p.1 1 + √(1 - q) * p.2 0 1)) (by fun_prop)).mul
      (hu.measurable_partial.comp (f := fun p : (Fin 3 → ℝ) × (Fin 2 → Fin 3 → ℝ) =>
        (√q * p.1 0 + √(1 - q) * p.2 1 0, √q * p.1 2 + √(1 - q) * p.2 1 2)) (by fun_prop))
  have hGb : ∀ z τ, |G z τ| ≤ D ^ 2 := fun z τ => by
    rw [hG, abs_mul]
    nlinarith [hu.abs_partial_le (√q * z 0 + √(1 - q) * τ 0 0) (√q * z 1 + √(1 - q) * τ 0 1),
      hu.abs_partial_le (√q * z 0 + √(1 - q) * τ 1 0) (√q * z 2 + √(1 - q) * τ 1 2),
      abs_nonneg (w (√q * z 0 + √(1 - q) * τ 0 0) (√q * z 1 + √(1 - q) * τ 0 1)),
      abs_nonneg (w (√q * z 0 + √(1 - q) * τ 1 0) (√q * z 2 + √(1 - q) * τ 1 2))]
  have hE₁fun : E₁ = fun z a => pairFieldEnergy c u (fun i => √q * z i + √(1 - q) * a i) :=
    funext fun z => funext fun a => hE₁ z a
  have hE₂fun : E₂ = fun z b => ∑ j, ψ (√q * z j + √(1 - q) * b j) :=
    funext fun z => funext fun b => hE₂ z b
  have hGfun : G = fun z τ =>
      w (√q * z 0 + √(1 - q) * τ 0 0) (√q * z 1 + √(1 - q) * τ 0 1) *
        w (√q * z 0 + √(1 - q) * τ 1 0) (√q * z 2 + √(1 - q) * τ 1 2) :=
    funext fun z => funext fun τ => hG z τ
  -- transport to the split coordinates
  have hγm : Measurable fun p : ((Fin m → ℝ) × (Fin 3 → ℝ)) × ((Fin m → ℝ) × (Fin 3 → ℝ)) =>
      E₁ p.1.1 p.2.1 + E₂ p.1.2 p.2.2 + δ p.1.1 p.1.2 p.2.1 p.2.2 :=
    ((hE₁m.comp (f := fun p : ((Fin m → ℝ) × (Fin 3 → ℝ)) × ((Fin m → ℝ) × (Fin 3 → ℝ)) =>
        (p.1.1, p.2.1)) (by fun_prop)).add
      (hE₂m.comp (f := fun p : ((Fin m → ℝ) × (Fin 3 → ℝ)) × ((Fin m → ℝ) × (Fin 3 → ℝ)) =>
        (p.1.2, p.2.2)) (by fun_prop))).add hδm
  have hhm : Measurable fun p : ((Fin m → ℝ) × (Fin 3 → ℝ)) ×
      (Fin 2 → (Fin m → ℝ) × (Fin 3 → ℝ)) => G p.1.2 (fun r => (p.2 r).2) :=
    hGm.comp (f := fun p : ((Fin m → ℝ) × (Fin 3 → ℝ)) ×
      (Fin 2 → (Fin m → ℝ) × (Fin 3 → ℝ)) => (p.1.2, fun r => (p.2 r).2)) (by fun_prop)
  have hRT := integral_integral_pi_tilted_comp_of_map_eq
    (ρ := Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1)
    (ν := Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1)
    (ρ₀ := (Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin 3 => gaussianReal 0 1))
    (ν₀ := (Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin 3 => gaussianReal 0 1)) (R := Fin 2) (Tz := T) (Tξ := T)
    hTmp.measurable hTmp.measurable hTmp.map_eq hTmp.map_eq
    (h := fun z₀ τ₀ => G z₀.2 (fun r => (τ₀ r).2))
    (γ := fun z₀ x₀ => E₁ z₀.1 x₀.1 + E₂ z₀.2 x₀.2 + δ z₀.1 z₀.2 x₀.1 x₀.2) hhm hγm
  have hQ : (∫ z : Fin (m + 3) → ℝ, ∫ τ : Fin 2 → Fin (m + 3) → ℝ,
        w (√q * z (φ (Sum.inr 0)) + √(1 - q) * τ 0 (φ (Sum.inr 0)))
          (√q * z (φ (Sum.inr 1)) + √(1 - q) * τ 0 (φ (Sum.inr 1))) *
        w (√q * z (φ (Sum.inr 0)) + √(1 - q) * τ 1 (φ (Sum.inr 0)))
          (√q * z (φ (Sum.inr 2)) + √(1 - q) * τ 1 (φ (Sum.inr 2)))
      ∂(Measure.pi fun _ : Fin 2 =>
        (Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1).tilted
          fun ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k))
      ∂(Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1)) =
      ∫ z : (Fin m → ℝ) × (Fin 3 → ℝ), ∫ σ : Fin 2 → (Fin m → ℝ) × (Fin 3 → ℝ),
        G z.2 (fun i => (σ i).2)
        ∂(Measure.pi fun _ : Fin 2 => ((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin 3 => gaussianReal 0 1)).tilted
          fun p => E₁ z.1 p.1 + E₂ z.2 p.2 + δ z.1 z.2 p.1 p.2)
        ∂((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin 3 => gaussianReal 0 1)) := by
    rw [← hRT]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have e2 : (fun ξ : Fin (m + 3) → ℝ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k))
        = fun ξ => E₁ (T z).1 (T ξ).1 + E₂ (T z).2 (T ξ).2 + δ (T z).1 (T z).2 (T ξ).1 (T ξ).2 :=
      funext fun ξ => hsplit z ξ
    rw [e2]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [hG, hT]
  rw [hQ]
  -- the second moment of the perturbation
  have hK : ∀ (z₂ b : Fin 3 → ℝ), ∫ z₁, ∫ a, δ z₁ z₂ a b ^ 2
      ∂((Measure.pi fun _ : Fin m => gaussianReal 0 1).tilted (E₁ z₁))
      ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) ≤ 1200 * (c * D) := fun z₂ b => by
    have h := integral_integral_pairDelta_sq_le hu hsymm hc hsmall hψm hψ1 hψfix
      (fun j => √q * z₂ j + √(1 - q) * b j)
    simp only [hδ, hE₁fun]
    exact h
  have hH : Measurable fun x : ((Fin m → ℝ) × (Fin m → ℝ)) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) =>
      δ x.1.1 x.2.1 x.1.2 x.2.2 ^ 2 :=
    (hδm.comp (f := fun x : ((Fin m → ℝ) × (Fin m → ℝ)) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) =>
      ((x.1.1, x.2.1), (x.1.2, x.2.2))) (by fun_prop)).pow_const 2
  have hKδ := integral_integral_tilted_prod_le
    (μ := Measure.pi fun _ : Fin m => gaussianReal 0 1)
    (ν := Measure.pi fun _ : Fin 3 => gaussianReal 0 1)
    (η₁ := Measure.pi fun _ : Fin m => gaussianReal 0 1)
    (η₂ := Measure.pi fun _ : Fin 3 => gaussianReal 0 1) (E₁ := E₁) (E₂ := E₂)
    (H := fun z₁ a z₂ b => δ z₁ z₂ a b ^ 2) (C := 11 ^ 2) (K := 1200 * (c * D))
    hE₁m hE₁b hE₂m hE₂b hH (fun z₁ a z₂ b => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hδb _ _ _ _) 2) hK
  have hperturb := abs_integral_integral_pi_tilted_prod_add_sub_le (I := Fin 2)
    (μ := Measure.pi fun _ : Fin m => gaussianReal 0 1)
    (ν := Measure.pi fun _ : Fin 3 => gaussianReal 0 1)
    (η₁ := Measure.pi fun _ : Fin m => gaussianReal 0 1)
    (η₂ := Measure.pi fun _ : Fin 3 => gaussianReal 0 1) (E₁ := E₁) (E₂ := E₂) (δ := δ) (G := G)
    (Real.sqrt_pos.2 hc0) hE₁m hE₁b hE₂m hE₂b hδm hδb hGm hGb hKδ
  -- the decoupled main term
  have hQ2 : (∫ z₂ : Fin 3 → ℝ, ∫ τ : Fin 2 → Fin 3 → ℝ, G z₂ τ
      ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).tilted (E₂ z₂))
      ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 1)) =
      rStar[q, ψ] / (c * ((m + 3 : ℕ) : ℝ)) ^ 2 := by
    rw [hE₂fun, hGfun]
    exact integral_integral_pi_tilted_three_sites_eq hu hα.ne' hψm hψ1 hψfix
  rw [← hQ2]
  refine hperturb.trans ?_
  have hs : 0 < √c := Real.sqrt_pos.2 hc0
  have hss : √c * √c = c := Real.mul_self_sqrt hc0.le
  have h1 : (√c)⁻¹ * (((2 : ℕ) : ℝ) ^ 2 * (1200 * (c * D))) = 4800 * D * √c := by
    rw [inv_mul_eq_iff_eq_mul₀ hs.ne']
    push_cast
    have : √c * (4800 * D * √c) = 4800 * D * (√c * √c) := by ring
    rw [this, hss]
    ring
  simp only [Fintype.card_fin]
  rw [h1, show 2 * (((2 : ℕ) : ℝ) * 11) = 44 by norm_num]
  have he : 0 ≤ Real.exp 44 := (Real.exp_pos 44).le
  have hD4 : 0 ≤ D ^ 4 := by positivity
  calc Real.exp 44 * ((√c * (D ^ 2) ^ 2 + 4800 * D * √c) / 2)
      ≤ Real.exp 44 * ((D ^ 4 + 4800 * D) * √c) := by
        refine mul_le_mul_of_nonneg_left ?_ he
        nlinarith [mul_nonneg hD4 hs.le, mul_nonneg hD hs.le]
    _ = _ := by ring

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPairDelta
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationZero
import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedBlockPerturbation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSumSplit
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTwoCavity
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensity
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyIncrement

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
  let fl : Fin m ↪ Fin M := Function.Embedding.inl.trans φ.toEmbedding
  let fr : Fin n ↪ Fin M := Function.Embedding.inr.trans φ.toEmbedding
  have hdisj : Disjoint (univ.map fl) (univ.map fr) := by
    simp [fl, fr, Finset.disjoint_left]
  have hU : univ.map fl ∪ univ.map fr = univ := by
    ext x
    simp only [mem_union, mem_map, mem_univ, true_and, iff_true]
    rcases h : φ.symm x with i | j
    · exact Or.inl ⟨i, by simp [fl, ← h]⟩
    · exact Or.inr ⟨j, by simp [fr, ← h]⟩
  have h := pairFieldSum_union_add c hu hdisj Y
  rw [hU] at h
  simp only [pairFieldEnergy_def, h, Finset.sum_map, ← Finset.map_erase]
  rfl

/-- **The decoupled main term of (5.102).** For three decoupled sites whose Gibbs law is the
product of the tilted laws with log-density `ψ(θ(z_j, ·))`, the average of the pair product of two
replicas is `r* / α²`, where `r*` is the overlap constant (5.67) of the fixed point `ψ` of density
`α`. This is the two-cavity computation together with `ψ' = α ∫∫ w(·, θ) d(tilted law)` (5.68). -/
theorem integral_integral_pi_tilted_three_sites_eq {u w w₁ : ℝ → ℝ → ℝ} {D α q : ℝ}
    (hu : PairPotential u w w₁ D) (hα : α ≠ 0) {ψ : ℝ → ℝ}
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
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have h8 := integral_integral_pi_tilted_pi_two_cavity (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1) (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hθ
    (measurable_of_tiltedFieldOperator_fixedPoint_pairPotential hu hθ hψ) hψ1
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
    hθ hψ _).deriv, mul_comm]


/-- The perturbation of the energy when `n` constraints are decoupled from `m` others (their
interaction, minus the field `ψ`, plus the energy among them) is jointly measurable. -/
theorem measurable_pairDelta {u : ℝ → ℝ → ℝ} (hu : Measurable (uncurry u)) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (c a b : ℝ) {m n : ℕ} :
    Measurable fun x : ((Fin m → ℝ) × (Fin n → ℝ)) × ((Fin m → ℝ) × (Fin n → ℝ)) =>
      c * ∑ i, ∑ j, u (a * x.1.1 i + b * x.2.1 i) (a * x.1.2 j + b * x.2.2 j) -
        ∑ j, ψ (a * x.1.2 j + b * x.2.2 j) +
        pairFieldEnergy c u fun j => a * x.1.2 j + b * x.2.2 j :=
  (((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    hu.comp (Measurable.prodMk (by fun_prop) (by fun_prop))).const_mul c).sub
    (Finset.measurable_sum _ fun j _ => hψ.comp (by fun_prop))).add
    ((measurable_pairFieldEnergy_mul_add_mul hu c a b).comp
      (f := fun x : ((Fin m → ℝ) × (Fin n → ℝ)) × ((Fin m → ℝ) × (Fin n → ℝ)) =>
        (x.1.2, x.2.2)) (by fun_prop))

/-- **Decoupling three sites (5.102).** For a bounded function `G` of the fields of replicas at
three sites, the quenched replica average for the pair energy of `m + 3` constraints differs from
the average for three decoupled sites with field `ψ` by `O(√c)`, where `ψ` is the fixed point of
density `c (m + 3)`. The replica index `I` is arbitrary. -/
theorem abs_integral_three_sites_sub_decoupled_le {I : Type*} [Fintype I]
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (hsymm : ∀ x y, u x y = u y x)
    {N m : ℕ} {c : ℝ} (hc : c = 1 / ((N : ℝ) + 1)) {q : ℝ}
    (hsmall : 4 * Real.exp 4 * (c * ((m + 3 : ℕ) : ℝ)) * D ≤ 1) (φ : Fin m ⊕ Fin 3 ≃ Fin (m + 3))
    {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψ1 : ∀ y, |ψ y| ≤ 1)
    (hψ : ∀ y, ψ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * ((m + 3 : ℕ) : ℝ)) u ψ y)
    {G : (Fin 3 → ℝ) → (I → Fin 3 → ℝ) → ℝ}
    (hG : Measurable fun p : (Fin 3 → ℝ) × (I → Fin 3 → ℝ) => G p.1 p.2) {A : ℝ}
    (hGA : ∀ z τ, |G z τ| ≤ A) :
    |(∫ z, ∫ τ, G (fun j => z (φ (Sum.inr j))) (fun r j => τ r (φ (Sum.inr j)))
      ∂(Measure.pi fun _ : I => (Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1).tilted
        fun ξ => pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k)
      ∂(Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1)) -
      ∫ z, ∫ τ, G z τ ∂(Measure.pi fun _ : I =>
        (Measure.pi fun _ : Fin 3 => gaussianReal 0 1).tilted
          fun b => ∑ j, ψ (√q * z j + √(1 - q) * b j))
        ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 1)| ≤
      Real.exp (2 * (Fintype.card I * 11)) *
        ((√c * A ^ 2 + (√c)⁻¹ * ((Fintype.card I : ℝ) ^ 2 * (1200 * (c * D)))) / 2) := by
  have hD : 0 ≤ D := hu.D_nonneg
  have hc0 : 0 < c := by rw [hc]; positivity
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  have hαD : c * ((m + 3 : ℕ) : ℝ) * D ≤ 1 :=
    le_one_of_four_mul_exp_four_mul_le_one (by positivity) (by rwa [← mul_assoc])
  push_cast at hαD
  have hcD : 0 ≤ c * D := by positivity
  have hcmD : 0 ≤ c * m * D := by positivity
  have hE₁ := measurable_pairFieldEnergy_mul_add_mul (M := m) hum c √q √(1 - q)
  have hE₂ : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ∑ j, ψ (√q * p.1 j + √(1 - q) * p.2 j) :=
    Finset.measurable_sum _ fun j _ => hψm.comp (by fun_prop)
  have hE₂b (z b : Fin 3 → ℝ) : |∑ j, ψ (√q * z j + √(1 - q) * b j)| ≤ 3 := by
    simpa using Finset.abs_sum_le_card_mul_of_abs_le
      (fun j : Fin 3 => ψ (√q * z j + √(1 - q) * b j)) (C := 1) fun j => hψ1 _
  have hδ := measurable_pairDelta (m := m) (n := 3) hum hψm c √q √(1 - q)
  have hδb (z₁ : Fin m → ℝ) (z₂ : Fin 3 → ℝ) (a : Fin m → ℝ) (b : Fin 3 → ℝ) :=
    (abs_pairDelta_le hu.abs_le hc0.le hψ1 (fun i => √q * z₁ i + √(1 - q) * a i)
      (fun j => √q * z₂ j + √(1 - q) * b j)).trans (by linarith : _ ≤ (11 : ℝ))
  have hT := measurePreserving_pi_sum_split φ fun _ => gaussianReal 0 1
  have h := integral_integral_pi_tilted_comp_of_map_eq (R := I) hT.measurable hT.measurable
    hT.map_eq hT.map_eq (h := fun p τ => G p.2 fun r => (τ r).2)
    (γ := fun p t => pairFieldEnergy c u (fun i => √q * p.1 i + √(1 - q) * t.1 i) +
      ∑ j, ψ (√q * p.2 j + √(1 - q) * t.2 j) +
      (c * ∑ i, ∑ j, u (√q * p.1 i + √(1 - q) * t.1 i) (√q * p.2 j + √(1 - q) * t.2 j) -
        ∑ j, ψ (√q * p.2 j + √(1 - q) * t.2 j) +
        pairFieldEnergy c u fun j => √q * p.2 j + √(1 - q) * t.2 j))
    (hG.comp (f := fun p : ((Fin m → ℝ) × (Fin 3 → ℝ)) × (I → (Fin m → ℝ) × (Fin 3 → ℝ)) =>
      (p.1.2, fun r => (p.2 r).2)) (by fun_prop))
    (((hE₁.comp (f := fun p : ((Fin m → ℝ) × (Fin 3 → ℝ)) × ((Fin m → ℝ) × (Fin 3 → ℝ)) =>
      (p.1.1, p.2.1)) (by fun_prop)).add (hE₂.comp (f := fun p :
        ((Fin m → ℝ) × (Fin 3 → ℝ)) × ((Fin m → ℝ) × (Fin 3 → ℝ)) => (p.1.2, p.2.2))
        (by fun_prop))).add hδ)
  have hsplit (A B P S : ℝ) : A + S + (B - S + P) = A + B + P := by ring
  have hE₁b (z a : Fin m → ℝ) := abs_pairFieldEnergy_le (c := c) hu.abs_le
    fun i => √q * z i + √(1 - q) * a i
  have hKδ := integral_integral_tilted_prod_le (ν := Measure.pi fun _ : Fin 3 => gaussianReal 0 1)
    (η₂ := Measure.pi fun _ : Fin 3 => gaussianReal 0 1) hE₁ hE₁b hE₂ hE₂b
    (hδ.comp (f := fun x : ((Fin m → ℝ) × (Fin m → ℝ)) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) =>
      ((x.1.1, x.2.1), (x.1.2, x.2.2))) (by fun_prop) |>.pow_const 2)
    (fun z₁ a z₂ b => (abs_pow _ 2).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hδb z₁ z₂ a b) 2))
    fun z₂ b => integral_integral_pairDelta_sq_le hu hsymm hc hsmall hψ
      fun j => √q * z₂ j + √(1 - q) * b j
  refine (congrArg (fun x : ℝ => |x - _|) (Eq.trans ?_ h)).trans_le
    (abs_integral_integral_pi_tilted_prod_add_sub_le (Real.sqrt_pos.2 hc0) hE₁ hE₁b hE₂ hE₂b hδ
      hδb hG hGA hKδ)
  simp only [hsplit, pairFieldEnergy_eq_block_add c hsymm φ]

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
  have hD : 0 ≤ D := hu.D_nonneg
  have hc0 : 0 < c := by rw [hc]; positivity
  have hα : 0 < c * ((m + 3 : ℕ) : ℝ) := by positivity
  obtain ⟨hψm, hψ1, hψfix⟩ :=
    fieldFixedPoint_spec hu.abs_le hu.measurable_fst hu.continuous_snd hα.le hsmall q
  have hG : Measurable fun p : (Fin 3 → ℝ) × (Fin 2 → Fin 3 → ℝ) =>
      w (√q * p.1 0 + √(1 - q) * p.2 0 0) (√q * p.1 1 + √(1 - q) * p.2 0 1) *
        w (√q * p.1 0 + √(1 - q) * p.2 1 0) (√q * p.1 2 + √(1 - q) * p.2 1 2) :=
    (hu.measurable_partial.comp (Measurable.prodMk (by fun_prop) (by fun_prop))).mul
      (hu.measurable_partial.comp (Measurable.prodMk (by fun_prop) (by fun_prop)))
  have h := abs_integral_three_sites_sub_decoupled_le hu hsymm hc hsmall φ hψm hψ1 hψfix
    (G := fun z τ => w (√q * z 0 + √(1 - q) * τ 0 0) (√q * z 1 + √(1 - q) * τ 0 1) *
      w (√q * z 0 + √(1 - q) * τ 1 0) (√q * z 2 + √(1 - q) * τ 1 2)) hG
    (A := D * D) fun z τ => (abs_mul _ _).trans_le
      (mul_le_mul (hu.abs_partial_le _ _) (hu.abs_partial_le _ _) (abs_nonneg _) hD)
  rw [integral_integral_pi_tilted_three_sites_eq hu hα.ne' hψ1 hψfix] at h
  refine h.trans ?_
  have hs : 0 < √c := Real.sqrt_pos.2 hc0
  have h1 : (√c)⁻¹ * (((2 : ℕ) : ℝ) ^ 2 * (1200 * (c * D))) = 4800 * D * √c := by
    rw [inv_mul_eq_iff_eq_mul₀ hs.ne']
    linear_combination (-4800 * D) * Real.mul_self_sqrt hc0.le
  rw [Fintype.card_fin, h1, show 2 * (((2 : ℕ) : ℝ) * 11) = 44 by norm_num, mul_assoc (Real.exp 44)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 44).le
  nlinarith [mul_nonneg (pow_nonneg hD 4) hs.le, mul_nonneg hD hs.le]

end SpinGlasses

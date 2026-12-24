/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityContraction
public import LeanMachineLearning.SpinGlasses.Talagrand.SpinDecorrelation.SKCorrelationDecay
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.SiteSymmetry

/-!
# Contraction of the overlap variance (Talagrand's Proposition 1.6.6)

Site symmetry gives `ν((R - q)²) = ν((ε₁ε₂ - q)(R - q))`, the decoupled endpoint evaluates the
right-hand side at `t = 0` to `(1 - q²)/(N+1)` (Lemma 1.6.2 and the fixed-point equation), and
Proposition 1.6.5 bounds the difference by a small multiple of `ν((R - q)²)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- The part of `(ε - q) φ(D + ε x)`, `ε = ±1`, that is odd about `D`: with `O` and `V` half the
difference and half the sum of `φ(D + x)` and `φ(D - x)`, it is
`(O - q O ε) + (V ε - q V)`. -/
theorem sign_sub_mul_comp_add_mul (φ : ℝ → ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (q D x : ℝ) :
    (ε - q) * φ (D + ε * x) =
      ((φ (D + x) - φ (D - x)) / 2 - q * ((φ (D + x) - φ (D - x)) / 2 * ε)) -
        (-1) * ((φ (D + x) + φ (D - x)) / 2 * ε - q * ((φ (D + x) + φ (D - x)) / 2)) := by
  rcases hε with rfl | rfl <;> ring_nf

/-- Lemma 1.6.2 for two replicas with the fixed-point equation: `ν₀(F ε₁ε₂) = q ν₀(F)` for every
function `F` of the old spins. -/
theorem sk_cavity_decoupled_mul_last_pair (N : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (F : (Fin 2 → Fin N → ℤˣ) → ℝ) :
    ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        F (fun r i => σ r i.castSucc) * ((σ 0 (Fin.last N) : ℝ) * (σ 1 (Fin.last N) : ℝ))
        ∂(Measure.pi fun _ : Fin 2 =>
          Measure.count.tilted ((skCavityEnergy% N β q (skCavityBase% N β h)) (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
    q * ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        F (fun r i => σ r i.castSucc)
        ∂(Measure.pi fun _ : Fin 2 =>
          Measure.count.tilted ((skCavityEnergy% N β q (skCavityBase% N β h)) (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  have h1 := sk_cavity_decoupled_endpoint N 2 β q h Finset.univ F
  have h0 := sk_cavity_decoupled_endpoint N 2 β q h ∅ F
  simp only [Finset.card_univ, Fintype.card_fin, Fin.prod_univ_two, mul_right_comm β _ (√q),
    hfix] at h1
  simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero, integral_const,
    probReal_univ, one_smul, one_mul] at h0
  exact h1.trans (congrArg (q * ·) h0.symm)

/-- **Talagrand's Eq. (1.158), for an arbitrary function of the overlap.** At the decoupled
endpoint, with `D = R⁻ - q` the truncated overlap deviation and `x = 1/(N+1)`, the average of
`(ε₁ε₂ - q) φ(R - q)` is `(1 - q²)` times the average of `(φ(D + x) - φ(D - x)) / 2`, by
Lemma 1.6.2 and the fixed-point equation: `ν₀(F ε₁ε₂) = q ν₀(F)` for every function `F` of the old
spins, so that only the part of `φ` that is odd about `D` survives. -/
theorem sk_cavity_decoupled_odd_part (N : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (φ : ℝ → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((σ 0 (Fin.last N) : ℝ) * (σ 1 (Fin.last N) : ℝ) - q) *
          φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
    (1 - q ^ 2) * ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        (φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ 0 i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ 1 i.castSucc : ℝ)) - q + (N + 1 : ℝ)⁻¹) -
          φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ 0 i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ 1 i.castSucc : ℝ)) - q - (N + 1 : ℝ)⁻¹)) / 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  intro B E
  let D : (Fin 2 → Fin N → ℤˣ) → ℝ := fun ρ =>
    (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ 0 i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ 1 i : ℝ)) - q
  let O : (Fin 2 → Fin N → ℤˣ) → ℝ := fun ρ =>
    (φ (D ρ + (N + 1 : ℝ)⁻¹) - φ (D ρ - (N + 1 : ℝ)⁻¹)) / 2
  let V : (Fin 2 → Fin N → ℤˣ) → ℝ := fun ρ =>
    (φ (D ρ + (N + 1 : ℝ)⁻¹) + φ (D ρ - (N + 1 : ℝ)⁻¹)) / 2
  let ν₀ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun Ψ =>
    ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, Ψ σ
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E (π / 2) g' ω))
      ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
  have hlast (F : (Fin 2 → Fin N → ℤˣ) → ℝ) :
      ν₀ (fun σ => F (fun r i => σ r i.castSucc) *
        ((σ 0 (Fin.last N) : ℝ) * (σ 1 (Fin.last N) : ℝ))) =
      q * ν₀ (fun σ => F fun r i => σ r i.castSucc) :=
    sk_cavity_decoupled_mul_last_pair N β q h hfix F
  have hsub (c : ℝ) (F G : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) :
      ν₀ (fun σ => F σ - c * G σ) = ν₀ F - c * ν₀ G :=
    integral_nested_gibbs_sub_mul _ _ (E (π / 2)) (fun a => by dsimp [E, B]; fun_prop) c F G
  have hf (σ : Fin 2 → Fin (N + 1) → ℤˣ) :
      ((σ 0 (Fin.last N) : ℝ) * (σ 1 (Fin.last N) : ℝ) - q) *
          φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) =
        (O (fun r i => σ r i.castSucc) - q * (O (fun r i => σ r i.castSucc) *
          ((σ 0 (Fin.last N) : ℝ) * (σ 1 (Fin.last N) : ℝ)))) -
        (-1) * (V (fun r i => σ r i.castSucc) * ((σ 0 (Fin.last N) : ℝ) * (σ 1 (Fin.last N) : ℝ)) -
          q * V fun r i => σ r i.castSucc) := by
    rw [← sign_sub_mul_comp_add_mul φ (Int.units_cast_mul_eq_one_or _ _),
      sk_overlap_succ_eq_cavity N (σ 0) (σ 1)]
    exact congrArg₂ _ rfl (congrArg φ (by ring))
  refine (congrArg ν₀ (funext hf)).trans <|
    .trans ?_ (rfl : (1 - q ^ 2) * ν₀ (fun σ => O fun r i => σ r i.castSucc) = _)
  simp only [hsub, hlast]
  ring

/-- **Site symmetry, Eq. (1.157), for a power of the overlap:**
`ν((R - q)^(m+1)) = ν((ε₁ε₂ - q)(R - q)^m)`. -/
theorem sk_overlap_pow_succ_eq_last_site (N : ℕ) (β q h : ℝ) (m : ℕ) :
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (m + 1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) =
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((σ 0 (Fin.last N) : ℝ) * (σ 1 (Fin.last N) : ℝ) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ m
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  let R : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ := fun σ =>
    (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q
  let ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun Φ =>
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, Φ σ
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  have hpow : (fun σ => R σ ^ (m + 1)) = fun σ => R σ * R σ ^ m := funext fun σ => pow_succ' _ _
  exact (congrArg ν hpow).trans <| sk_overlap_mul_eq_last_site_of_perm N 2 β h q ν (fun _ => rfl)
    0 1 (fun σ => R σ ^ m) fun pm σ => by
      simp only [R, dotProduct]
      rw [Equiv.sum_comp pm fun i => (σ 0 i : ℝ) * (σ 1 i : ℝ)]

/-- **Proposition 1.6.5 for `f = (ε₁ε₂ - q)(R - q)^(2k+1)`.**  The Hölder pair
`((2k+2)/(2k+1), 2k+2)` and `|ε₁ε₂ - q| ≤ 2` give
`|ν(f) - ν₀(f)| ≤ 16 β² exp (64 β²) ν((R - q)^(2k+2))`. -/
theorem sk_last_site_overlap_pow_nu_sub_nu_zero_le (N : ℕ) (β q h : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |(∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((σ 0 (Fin.last N) : ℝ) * (σ 1 (Fin.last N) : ℝ) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * k + 1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((σ 0 (Fin.last N) : ℝ) * (σ 1 (Fin.last N) : ℝ) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * k + 1)
        ∂(Measure.pi fun _ : Fin 2 =>
          Measure.count.tilted ((skCavityEnergy% N β q (skCavityBase% N β h)) (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)| ≤
    16 * β ^ 2 * Real.exp (64 * β ^ 2) *
      ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * k + 2)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  let Ab : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ := fun σ =>
    (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q
  let f : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ := fun σ =>
    ((σ 0 (Fin.last N) : ℝ) * (σ 1 (Fin.last N) : ℝ) - q) * Ab σ ^ (2 * k + 1)
  let ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun Φ =>
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, Φ σ
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  have hV0 : 0 ≤ ν (fun σ => Ab σ ^ (2 * k + 2)) :=
    integral_nonneg fun g => integral_nonneg fun σ =>
      Even.pow_nonneg ⟨k + 1, by ring⟩ _
  have he : Even (2 * k + 2) := ⟨k + 1, by ring⟩
  have hpr : (((2 * k + 2 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)).HolderConjugate
      ((2 * k + 2 : ℕ) : ℝ) := by
    have := Real.HolderConjugate.succ_div_self (by positivity : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ))
    rwa [← Nat.cast_succ] at this
  have h165 := sk_cavity_nu_sub_nu_zero_le N 2 β q h hq f hpr
  simp only [Real.rpow_natCast, he.pow_abs] at h165
  have hX1 : ν (fun σ => |f σ| ^ (((2 * k + 2 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ))) ≤
      2 ^ (((2 * k + 2 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * ν (fun σ => Ab σ ^ (2 * k + 2)) :=
    (integral_integral_sk_replica_mono N 2 β h fun σ => Real.abs_mul_pow_rpow_le (b := Ab σ)
      (Int.abs_units_cast_mul_sub_le_two (σ 0 (Fin.last N)) (σ 1 (Fin.last N)) hq)
      hpr.nonneg (mul_div_cancel₀ _ (by positivity)) he).trans_eq
        (by simp only [integral_const_mul]; rfl)
  have habs := rpow_mul_rpow_le_mul_of_le_rpow_mul hpr (c := 2) (by norm_num) hV0
    (integral_nonneg fun g => integral_nonneg fun σ => Real.rpow_nonneg (abs_nonneg _) _) hX1
  have hC : 2 * (((2 : ℕ) : ℝ)) ^ 2 * β ^ 2 * Real.exp (4 * (((2 : ℕ) : ℝ) + 2) ^ 2 * β ^ 2) =
      8 * β ^ 2 * Real.exp (64 * β ^ 2) := by norm_num
  exact (h165.trans (mul_le_mul_of_nonneg_left habs (by positivity))).trans_eq (by rw [hC]; ring)

/-- **Absorption step of Talagrand's Propositions 1.6.6 and 1.6.7.** Site symmetry turns
`ν((R - q)^(2k+2))` into `ν((ε₁ε₂ - q)(R - q)^(2k+1))`; Proposition 1.6.5 with the Hölder pair
`((2k+2)/(2k+1), 2k+2)` compares this with the decoupled average at the price of
`16 β² exp (64 β²) ν((R - q)^(2k+2))`, which the smallness hypothesis absorbs. -/
theorem sk_overlap_pow_le_two_nu_zero (N : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hsmall : 16 * β ^ 2 * Real.exp (64 * β ^ 2) ≤ 1 / 2) (k : ℕ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * k + 2)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
    2 * ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((σ 0 (Fin.last N) : ℝ) * (σ 1 (Fin.last N) : ℝ) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * k + 1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  intro B E Esk
  have hsite := sk_overlap_pow_succ_eq_last_site N β q h (2 * k + 1)
  have h165 := (abs_le.1 (sk_last_site_overlap_pow_nu_sub_nu_zero_le N β q h hq k)).2
  have hV0 : 0 ≤ ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * k + 2)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) :=
    integral_nonneg fun g => integral_nonneg fun σ => Even.pow_nonneg ⟨k + 1, by ring⟩ _
  have h4 := mul_le_mul_of_nonneg_right hsmall hV0
  dsimp only [B, E, Esk] at hsite h165 h4 ⊢
  linarith

/-- **One induction step for the overlap moments.** Combining the absorption step with the
decoupled endpoint: `ν((R - q)^(2k+2))` is at most `2 (1 - q²)` times the decoupled average of
`((D + x)^(2k+1) - (D - x)^(2k+1)) / 2`, where `D = R⁻ - q` and `x = 1/(N+1)`. -/
theorem sk_overlap_pow_le_two_odd_part (N : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hsmall : 16 * β ^ 2 * Real.exp (64 * β ^ 2) ≤ 1 / 2) (k : ℕ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * k + 2)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
    2 * ((1 - q ^ 2) * ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        (((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ 0 i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ 1 i.castSucc : ℝ)) - q + (N + 1 : ℝ)⁻¹) ^ (2 * k + 1) -
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ 0 i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ 1 i.castSucc : ℝ)) - q - (N + 1 : ℝ)⁻¹) ^ (2 * k + 1)) / 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) := by
  intro B E Esk
  have h1 := sk_overlap_pow_le_two_nu_zero N β q h hq hsmall k
  have h2 := sk_cavity_decoupled_odd_part N β q h hfix (fun a => a ^ (2 * k + 1))
  dsimp only at h1 h2 ⊢
  rw [h2] at h1
  exact h1

/-- **Talagrand's Proposition 1.6.6** (for the `(N+1)`-spin system). If
`16 β² exp (64 β²) ≤ 1/2` and `q` solves the fixed-point equation, then
`ν((R_{1,2} - q)²) ≤ 2 / (N + 1)`. -/
theorem sk_overlap_sq_le_two_div (N : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hsmall : 16 * β ^ 2 * Real.exp (64 * β ^ 2) ≤ 1 / 2) :
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ 2 / (N + 1 : ℝ) := by
  intro Esk
  have h1 := sk_overlap_pow_le_two_odd_part N β q h hq hfix hsmall 0
  dsimp only at h1
  have hx : ∀ D x : ℝ, ((D + x) ^ (2 * 0 + 1) - (D - x) ^ (2 * 0 + 1)) / 2 = x := fun D x => by
    ring
  simp only [hx, integral_const, probReal_univ, one_smul] at h1
  have hN : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have h2 : (1 - q ^ 2) * (N + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ :=
    mul_le_of_le_one_left (inv_nonneg.2 hN.le) (by nlinarith [sq_nonneg q, hq.1])
  calc _ ≤ _ := h1
    _ ≤ 2 * (N + 1 : ℝ)⁻¹ := by linarith
    _ = 2 / (N + 1 : ℝ) := by rw [div_eq_mul_inv]

end SpinGlasses

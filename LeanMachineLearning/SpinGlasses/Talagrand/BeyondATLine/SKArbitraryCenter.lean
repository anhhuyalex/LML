/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointResidual
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATProposition
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKZeroFieldOverlap
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.ReplicaSymmetryBreaking
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATLowerBound
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityContraction
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityDecoupledMonomials
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.SiteSymmetry

/-!
# Overlap bounds around an arbitrary center (Talagrand, Proposition 1.9.5(a))

For `x ∈ [0, 1]` the first-order cavity estimate centered at `x` (the cavity path with `q`
replaced by `x`; no fixed-point property is used) compares `ν(ε₁ε₂)` with its decoupled value
`Φ(x) = 𝔼 tanh²(β √x z + h)` up to `K ν(|R₁₂ - x|)`.  Site symmetry gives `ν(ε₁ε₂) = ν(R₁₂)`,
and Jensen's inequality gives `|ν(R₁₂) - x| ≤ ν(|R₁₂ - x|)`.  With the residual bound
`|x - q| ≤ K |x - Φ(x)|` of `SKModel/FixedPointResidual` this proves `|x - q| ≤ K ν(|R₁₂ - x|)`
(Eq. (1.279)); here the cavity is exact in `ε` so the book's `1/N` correction does not appear.

The residual bound needs `|β| < 1` or `h ≠ 0`: for `h = 0` and `|β| > 1` there are two fixed
points, and the bound is false at the other one. For `h = 0` the inequality (1.279) follows from the
lower bound of `ν(|R₁₂ - x|)` for `β² > 1` in `SKZeroFieldOverlap`, since `q > 0` is possible only
for `β² > 1`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Proposition 1.9.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Eq. (1.281)/(1.282) for an arbitrary center `x ∈ [0, 1]`.**  For the two-replica average `ν₂`
of the `(N+1)`-spin system,
`|ν₂(R₁₂) - Φ(x)| ≤ 8 β² e^{64 β²} ν₂(|R₁₂ - x|) `, `Φ(x) = 𝔼 tanh²(β √x z + h)`. -/
theorem sk_overlap_mean_sub_fixedPointMap_le (N : ℕ) (β h x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2) :
    |ν₂ (fun σ => (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ))) -
        ∫ z : ℝ, Real.tanh (β * Real.sqrt x * z + h) ^ 2 ∂(gaussianReal 0 1)| ≤
      8 * β ^ 2 * Real.exp (64 * β ^ 2) *
        ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x|) := by
  have hbd : ∀ σ : Fin 2 → Fin (N + 1) → ℤˣ,
      |((σ 0 (Fin.last N) : ℤˣ) : ℝ) * ((σ 1 (Fin.last N) : ℤˣ) : ℝ)| ≤ 1 := fun σ => by
    rw [abs_mul, abs_unit_intCast, abs_unit_intCast]; norm_num
  have T := sk_cavity_nu_sub_nu_zero_le_of_abs_le N 2 β x h hx
    (fun σ : Fin 2 → Fin (N + 1) → ℤˣ => ((σ 0 (Fin.last N) : ℤˣ) : ℝ) *
      ((σ 1 (Fin.last N) : ℤˣ) : ℝ)) (M := 1) hbd
  have P := sk_cavity_decoupled_endpoint_replicas N β x h ({0, 1} : Finset (Fin 2))
    (fun _ => (1 : ℝ))
  have hsym := sk_overlap_mul_eq_last_site_of_perm N 2 β h 0 ν₂ hν₂ 0 1 (fun _ => 1)
    (fun _ _ => rfl)
  simp only [mul_one, sub_zero] at hsym
  simp only [] at T P
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one,
    Finset.card_pair (show (0 : Fin 2) ≠ 1 by decide), Finset.prod_pair (show (0 : Fin 2) ≠ 1
      by decide), integral_tanh_pow_mul_z_sqrt_eq] at P
  rw [P] at T
  rw [← hν₂, ← hν₂] at T
  rw [hsym]
  have e : (2 : ℝ) * (2 : ℕ) ^ 2 * β ^ 2 * Real.exp (4 * (((2 : ℕ) : ℝ) + 2) ^ 2 * β ^ 2) * 1 =
      8 * β ^ 2 * Real.exp (64 * β ^ 2) := by
    norm_num
  rw [e] at T
  exact T

/-- **Jensen:** `|ν₂(R₁₂) - x| ≤ ν₂(|R₁₂ - x|)`. -/
theorem sk_abs_mean_overlap_sub_le (N : ℕ) (β h x : ℝ)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2) :
    |ν₂ (fun σ => (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ))) - x| ≤
      ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x|) := by
  obtain ⟨hadd, -, -, hconst⟩ := sk_replica_avg_calculus N 2 β h ν₂ hν₂
  have h1 := sk_nu_abs_le N β h 2 ν₂ hν₂
    (fun σ => (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x)
  have h2 : ν₂ (fun σ => (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x) =
      ν₂ (fun σ => (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ))) - x := by
    have := hadd (fun σ => (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ))) (fun _ => -x)
    rw [hconst] at this
    simp only [← sub_eq_add_neg] at this
    rw [this]
  rwa [h2] at h1

/-- For a center `x ≥ 1` the mean of `|R₁₂ - x|` is at least the mean of `|R₁₂ - 1|` and at least
`x - 1`. -/
private theorem sk_mean_abs_overlap_sub_one_le {N : ℕ} {β h x : ℝ}
    {ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ} (hν₂ : skReplicaAverage% N β h ν₂ 2)
    (hx1 : 1 ≤ x) :
    ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - 1|) ≤
      ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x|) ∧
    x - 1 ≤ ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x|) := by
  obtain ⟨-, -, hmono, hconst⟩ := sk_replica_avg_calculus N 2 β h ν₂ hν₂
  have hR (σ : Fin 2 → Fin (N + 1) → ℤˣ) := (abs_le.1
    (abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ) + 1) (by simp) (σ 0) (σ 1))).2
  constructor
  · refine hmono _ _ fun σ => ?_
    rw [abs_of_nonpos (by linarith [hR σ]), abs_of_nonpos (by linarith [hR σ])]
    linarith
  · refine (hconst (x - 1)).ge.trans (hmono _ _ fun σ => ?_)
    rw [abs_sub_comm]
    exact le_abs.2 (.inl (by linarith [hR σ]))

/-- Eq. (1.279) for a nonzero field: the proof with the cavity method. -/
private theorem sk_overlap_center_bound_of_ne_zero (β h q : ℝ) (hh : h ≠ 0)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ)
      (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
      (_ : ∀ Φ, ν₂ Φ = ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, Φ σ
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) (x : ℝ), 0 ≤ x →
      |x - q| ≤ K * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x|) := by
  obtain ⟨K₀, hK₀, hres⟩ := exists_abs_sub_le_mul_abs_sub_fixedPointMap (.inr hh) hfix
  set K₁ : ℝ := K₀ * (8 * β ^ 2 * Real.exp (64 * β ^ 2) + 1) with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  refine ⟨1 + K₁, by positivity, fun N ν₂ hν₂ x hx => ?_⟩
  have hD : ∀ y : ℝ, 0 ≤ ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - y|) := fun y =>
    sk_avg_nonneg N β h 2 ν₂ hν₂ _ fun σ => abs_nonneg _
  -- centers in `[0, 1]`
  have h01 : ∀ y ∈ Icc (0 : ℝ) 1, |y - q| ≤ K₁ * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
      ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - y|) :=
    fun y hy => by
    have c1 := sk_overlap_mean_sub_fixedPointMap_le N β h y hy ν₂ hν₂
    have c2 := sk_abs_mean_overlap_sub_le N β h y ν₂ hν₂
    have c3 : |y - ∫ z : ℝ, Real.tanh (β * Real.sqrt y * z + h) ^ 2 ∂(gaussianReal 0 1)| ≤
        (8 * β ^ 2 * Real.exp (64 * β ^ 2) + 1) * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
          ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - y|) := by
      refine (abs_sub_le y (ν₂ (fun σ => (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)))) _).trans ?_
      rw [abs_sub_comm y]
      linarith only [c1, c2]
    calc |y - q| ≤ K₀ * |y - ∫ z : ℝ, Real.tanh (β * Real.sqrt y * z + h) ^ 2
          ∂(gaussianReal 0 1)| := hres y hy
      _ ≤ K₀ * ((8 * β ^ 2 * Real.exp (64 * β ^ 2) + 1) * _) :=
          mul_le_mul_of_nonneg_left c3 hK₀.le
      _ = K₁ * _ := by rw [hK₁]; ring
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (h01 x ⟨hx, hx1⟩).trans (mul_le_mul_of_nonneg_right (by linarith)
      (hD x))
  · -- centers beyond `1`
    have hone := h01 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨hmon, hxm⟩ := sk_mean_abs_overlap_sub_one_le hν₂ hx1.le
    calc |x - q| ≤ (x - 1) + |1 - q| := by
          rw [abs_le]; constructor <;> cases abs_cases (1 - q) <;> linarith
      _ ≤ _ + K₁ * _ := add_le_add hxm (hone.trans' le_rfl)
      _ ≤ (1 + K₁) * _ := by nlinarith only [mul_le_mul_of_nonneg_left hmon hK₁0.le]

/-- **Proposition 1.9.5(a), Eq. (1.279).**  Let `q` be a fixed point of
`q = 𝔼 tanh²(β √q z + h)`.  There is `K`, depending only on `β, h, q` (not on `N` or `x`), such that
for every `N` and every center `x ≥ 0`, `|x - q| ≤ K ν(|R₁₂ - x|)` for the `(N+1)`-spin SK average.
For `h = 0` this holds at every fixed point, also at `q = 0`. -/
theorem sk_overlap_center_bound (β h q : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ)
      (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
      (_ : ∀ Φ, ν₂ Φ = ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, Φ σ
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) (x : ℝ), 0 ≤ x →
      |x - q| ≤ K * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x|) := by
  rcases eq_or_ne h 0 with rfl | hh
  swap
  · exact sk_overlap_center_bound_of_ne_zero β h q hh hfix
  have hle (N : ℕ) (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₂ : skReplicaAverage% N β 0 ν₂ 2)
      (x : ℝ) := (le_max_left _ _).trans (max_le_sk_mean_abs_overlap_sub_zero_field hν₂ x)
  rcases (fixedPoint_mem_Icc hfix).1.eq_or_lt with hq | hq
  · refine ⟨1, one_pos, fun N ν₂ hν₂ x hx => ?_⟩
    rw [← hq, sub_zero, abs_of_nonneg hx, one_mul]
    exact hle N ν₂ hν₂ x
  · -- a positive fixed point exists only for `β² > 1`
    simp only [add_zero] at hfix
    have hβ : 1 < β ^ 2 := by
      refine (one_lt_almeidaThouless_zero_field hq hfix).trans_le
        (mul_le_of_le_one_right (sq_nonneg β) ?_)
      refine (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
        (integrable_const (1 : ℝ)) (ae_of_all _ fun z => ?_)).trans_eq (by simp)
      have h1 := Real.tanh_sq_lt_one (β * Real.sqrt q * z)
      exact pow_le_one₀ (by linarith) (by linarith [sq_nonneg (Real.tanh (β * Real.sqrt q * z))])
    obtain ⟨c, hc, hcle⟩ := exists_pos_forall_le_sk_mean_abs_overlap_sub_zero_field hβ
    refine ⟨1 + q / c, by positivity, fun N ν₂ hν₂ x hx => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hcle N ν₂ hν₂ x) (div_nonneg hq.le hc.le)
    rw [div_mul_cancel₀ _ hc.ne'] at h1
    calc |x - q| ≤ x + q := abs_le.2 ⟨by linarith, by linarith⟩
      _ ≤ _ := (add_le_add (hle N ν₂ hν₂ x) h1).trans_eq (by ring)

/-- **From the mean of `|R₁₂ - x|` to its tail:** if the mean is at least `c`, where `0 ≤ c ≤ 2`,
then `|R₁₂ - x| ≥ c / 2` with a probability of at least `c / 6`. -/
theorem sk_indicator_lower_bound_of_le_mean_abs {N : ℕ} {β h x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hc2 : c ≤ 2) {ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ} (hν₂ : skReplicaAverage% N β h ν₂ 2)
    (hle : c ≤ ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x|)) :
    c / 6 ≤ ν₂ (fun σ => if c / 2 ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x| then 1 else 0) := by
  obtain ⟨hadd, hsmul, hmono, hconst⟩ := sk_replica_avg_calculus N 2 β h ν₂ hν₂
  have hR (σ : Fin 2 → Fin (N + 1) → ℤˣ) := abs_le.1
    (abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ) + 1) (by simp) (σ 0) (σ 1))
  rcases le_or_gt x 2 with hx2 | hx2
  · have h1 := average_abs_pow_succ_le_add_indicator ν₂ hadd hsmul hmono
      (fun σ => (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x) (A := 3)
      (fun σ => abs_le.2 ⟨by linarith [(hR σ).1], by linarith [(hR σ).2]⟩)
      (div_nonneg hc zero_le_two) 0
    simp only [zero_add, pow_one, pow_zero, hconst, mul_one] at h1
    linarith
  · -- the center is far from the values of the overlap
    refine (show c / 6 ≤ 1 by linarith).trans ((hconst 1).ge.trans (hmono _ _ fun σ => ?_))
    rw [ite_eq_left (le_abs.2 (.inr (by linarith [(hR σ).2])))]

/-- The probability of `|R₁₂ - x| ≥ t` is monotone in the threshold, also if the center moves. -/
private theorem sk_indicator_le_of_add_abs_sub_le {N : ℕ} {β h : ℝ}
    {ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ} (hν₂ : skReplicaAverage% N β h ν₂ 2)
    {t s x y : ℝ} (hts : t + |x - y| ≤ s) :
    ν₂ (fun σ => if s ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - y| then (1 : ℝ) else 0) ≤
    ν₂ (fun σ => if t ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x| then (1 : ℝ) else 0) := by
  refine sk_replica_avg_mono N 2 β h ν₂ hν₂ _ _ fun σ => ?_
  have h := abs_sub_le ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
    fun i : Fin (N + 1) => (σ 1 i : ℝ))) x y
  split_ifs with h1 h2
  exacts [le_rfl, absurd (by linarith) h2, zero_le_one, le_rfl]

/-- **Proposition 1.9.5(b), Eq. (1.280)** (beyond the AT line).  Let `q` be a fixed point,
`q̂ = 𝔼 tanh⁴`, and `β² (1 - 2q + q̂) > 1`.  There are `δ' > 0` and `N₀`,
independent of `x`, such that for every `N ≥ N₀` and every center `x ≥ 0`,
`ν(1{|R₁₂ - x| ≥ δ'}) ≥ δ'/(N+1)` for the `(N+1)`-spin SK average. -/
theorem sk_overlap_center_indicator (β h q qhat : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (hAT : 1 < β ^ 2 * (1 - 2 * q + qhat)) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
      (_ : ∀ Φ, ν₂ Φ = ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, Φ σ
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) (x : ℝ), 0 ≤ x →
      δ' / ((N : ℝ) + 1) ≤ ν₂ (fun σ => if δ' ≤ |(N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x|
        then 1 else 0) := by
  have hdiv {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) : δ / ((N : ℝ) + 1) ≤ δ :=
    div_le_self hδ (by linarith [N.cast_nonneg (α := ℝ)])
  rcases (fixedPoint_mem_Icc hfix).1.eq_or_lt with hq | hq
  · -- the fixed point `0` occurs only for `h = 0`
    obtain rfl : h = 0 := by_contra fun hh =>
      (fixedPointMap_pos hh (β * √q)).ne' (hfix.trans hq.symm)
    simp only [← hq, Real.sqrt_zero, mul_zero, zero_mul, add_zero, Real.tanh_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero] at hqhat
    obtain ⟨c, hc, hcle⟩ := exists_pos_forall_le_sk_mean_abs_overlap_sub_zero_field (β := β)
      (by simpa [← hq, ← hqhat] using hAT)
    have hm : 0 < min c 2 := lt_min hc two_pos
    refine ⟨min c 2 / 6, by positivity, 0, fun N _ ν₂ hν₂ x hx => (hdiv (by positivity) N).trans
      ((sk_indicator_lower_bound_of_le_mean_abs hx hm.le (min_le_right _ _) hν₂
        ((min_le_left _ _).trans (hcle N ν₂ hν₂ x))).trans
          (sk_indicator_le_of_add_abs_sub_le hν₂ (y := x) ?_))⟩
    rw [sub_self, abs_zero]
    linarith
  obtain ⟨δ, hδ, N₁, h192⟩ := sk_overlap_moment_lower_bounds_of_beyond_at β h q qhat hq hfix hqhat
      hAT
  obtain ⟨K, hK, hcen⟩ := sk_overlap_center_bound β h q hfix
  set c₀ : ℝ := min (δ / (4 * K)) 2
  have hc₀ : 0 < c₀ := lt_min (by positivity) two_pos
  set δ' : ℝ := min (δ / 4) (min (δ ^ 2 / 16) (c₀ / 6)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have l1 : δ' ≤ δ / 4 := min_le_left _ _
  have l2 : δ' ≤ δ ^ 2 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : δ' ≤ c₀ / 6 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ', hδ'0, N₁, fun N hN ν₂ hν₂ x hx => ?_⟩
  by_cases hxq : |x - q| ≤ δ / 4
  · -- the center is close to `q`; use Eq. (1.271)
    obtain ⟨hcub, hS⟩ := h192 N hN
    simp only [← hν₂] at hcub hS
    have hq1 : |q| ≤ 1 := by
      rw [abs_of_pos hq]
      exact (fixedPoint_mem_Icc hfix).2
    calc δ' / ((N : ℝ) + 1) ≤ δ ^ 2 / 16 / ((N : ℝ) + 1) := by gcongr
      _ = δ / 16 * (δ / ((N : ℝ) + 1)) := by ring
      _ ≤ δ / 16 * _ := mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ _ := sk_indicator_lower_bound_of_cubic N β h q δ hq1 hδ ν₂ hν₂ hcub
      _ ≤ _ := sk_indicator_le_of_add_abs_sub_le hν₂ (by linarith)
  · -- the center is far from `q`; use Eq. (1.279)
    have hDc := (min_le_left _ 2 : c₀ ≤ _).trans ((div_le_iff₀ (by positivity)).2
      (by linarith [hcen N ν₂ hν₂ x hx] : δ ≤ ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x|) *
          (4 * K)))
    refine (hdiv hδ'0.le N).trans (l3.trans ((sk_indicator_lower_bound_of_le_mean_abs hx hc₀.le
      (min_le_right _ _) hν₂ hDc).trans
        (sk_indicator_le_of_add_abs_sub_le hν₂ (y := x) ?_)))
    rw [sub_self, abs_zero]
    linarith

end SpinGlasses

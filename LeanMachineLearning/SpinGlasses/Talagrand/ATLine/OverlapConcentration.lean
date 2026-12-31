/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.BoundaryApproximation
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.SiteFieldReplicaSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFreeEnergyParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LevelSetFreeEnergy
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapLocalization
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKRandomField
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointResidual

/-!
# Concentration of the overlap of the SK model near a point of the replica symmetric region

Consider the SK model with fields `η i` at the sites, and suppose that `β`, `η` and the overlap `q`
of their fixed point equation satisfy the strict de Almeida–Thouless condition with fixed
constants. Then the overlap of two replicas is close to `q` up to an exponentially small
probability, also for the SK model with another inverse temperature `β'` and other fields `η'` that
are close to `β` and `η`. The constants do not depend on the number of spins or on the fields. The
bound for the free energy of two replicas at `(β, η)` is carried to `(β', η')` by the Lipschitz
bound `SpinGlasses.abs_integral_log_sum_exp_sk_replicas_site_field_sub_le`.

For a constant field `h ≠ 0` this gives the concentration with the same constants for all inverse
temperatures and fields near `(β, h)`.

## Main results

* `SpinGlasses.exists_pos_eventually_sk_site_field_pair_free_energy_gap_le`: the bound for the free
  energy of two replicas.
* `SpinGlasses.exists_forall_sk_site_field_overlap_tail_le`: the concentration.
* `SpinGlasses.exists_eventually_sk_overlap_tail_le_of_almeidaThouless_lt_one`: the case of a
  constant field.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace SpinGlasses

/-- The energy of the couplings of the SK model. -/
local notation "H[" N "; " β "; " g "; " σ "]" => (√N)⁻¹ * β * ∑ p : FinPairs N,
  g p * ((σ (Prod.fst (Subtype.val p)) : ℤ) : ℝ) * ((σ (Prod.snd (Subtype.val p)) : ℤ) : ℝ)

/-- The energy of the fields at the sites. -/
local notation "B[" η "; " σ "]" => ∑ i, η i * ((σ i : ℤ) : ℝ)

/-- The overlap of two configurations. -/
local notation "O[" N "; " σ "; " τ "]" =>
  (N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))

/-- **The two-replica free energy gap of the SK model near a point of the replica symmetric
region.** Let `β² ≤ K`, let `q ≥ q₀` be the overlap of the fields `η`, and assume the strict de
Almeida–Thouless condition with the margin `δ` and the lower bound `μ₀` for the mean square of the
magnetization. There is `κ > 0` such that for every `D > 0`, all large `N` and all `β'`, `η'`, the
additional energy `N κ (R - q)²` increases the mean free energy of two replicas of the SK model at
`(β', η')` by at most `N (D + 3 |β'² - β²| + 4 N⁻¹ ∑ i, |η' i - η i|)`. -/
theorem exists_pos_eventually_sk_site_field_pair_free_energy_gap_le {K δ q₀ μ₀ : ℝ} (hδ : 0 < δ)
    (hq₀ : 0 < q₀) (hμ₀ : 0 < μ₀) :
    ∃ κ > 0, ∀ D > 0, ∀ᶠ N : ℕ in atTop, ∀ {β q : ℝ} {η : Fin N → ℝ}, β ^ 2 ≤ K → q₀ ≤ q →
      (N : ℝ)⁻¹ * ∑ i, ∫ z, Real.tanh (β * √q * z + η i) ^ 2 ∂gaussianReal 0 1 = q →
      β ^ 2 * ((N : ℝ)⁻¹ * ∑ i, ∫ z, (1 - Real.tanh (β * √q * z + η i) ^ 2) ^ 2
        ∂gaussianReal 0 1) ≤ 1 - δ →
      μ₀ ≤ (N : ℝ)⁻¹ * ∑ i, (∫ z, Real.tanh (β * √q * z + η i) ∂gaussianReal 0 1) ^ 2 →
      ∀ (β' : ℝ) (η' : Fin N → ℝ),
      ∫ g : FinPairs N → ℝ, Real.log (∑ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
          Real.exp (H[N; β'; g; Prod.fst p] + H[N; β'; g; Prod.snd p] +
            (B[η'; Prod.fst p] + B[η'; Prod.snd p]) +
              N * (κ * (O[N; Prod.fst p; Prod.snd p] - q) ^ 2)))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) -
        2 * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp (H[N; β'; g; σ] + B[η'; σ]))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
        N * (D + 3 * |β' ^ 2 - β ^ 2| + 4 * ((N : ℝ)⁻¹ * ∑ i, |η' i - η i|)) := by
  obtain ⟨κ, hκ, hgap⟩ :=
    exists_pos_eventually_site_field_smart_path_gap_le (K := K) hδ hq₀ hμ₀
  refine ⟨κ, hκ, fun D hD => ?_⟩
  filter_upwards [hgap D hD, eventually_gt_atTop 0] with N hN₀ hN β q η hK hq hfix hAT hμ β' η'
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 := (hN₀ hK hq hfix hAT hμ 0 (Set.left_mem_Icc.2 (by positivity)) _ fun _ _ => rfl).2
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at h1
  rw [integral_fun_fst (fun g : FinPairs N → ℝ => Real.log (∑ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
      Real.exp (H[N; β; g; Prod.fst p] + H[N; β; g; Prod.snd p] +
        (B[η; Prod.fst p] + B[η; Prod.snd p]) +
          N * (κ * (O[N; Prod.fst p; Prod.snd p] - q) ^ 2)))),
    integral_fun_fst (fun g : FinPairs N → ℝ => Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp (H[N; β; g; σ] + B[η; σ])))] at h1
  simp only [probReal_univ, one_smul] at h1
  have h2 := abs_integral_log_sum_exp_sk_replicas_site_field_sub_le hN β' β η' η
    (fun (p : (Fin N → ℤˣ) × (Fin N → ℤˣ)) => ![p.1, p.2])
    fun p => N * (κ * (O[N; Prod.fst p; Prod.snd p] - q) ^ 2)
  have h3 := abs_integral_log_sum_exp_sk_replicas_site_field_sub_le hN β' β η' η
    (fun (σ : Fin N → ℤˣ) (_ : Unit) => σ) 0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin] at h2
  simp only [Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply, add_zero,
    Fintype.card_unit, Nat.cast_one, one_pow, one_mul] at h3
  simp only [← add_assoc] at h1 h2 ⊢
  push_cast at h2
  have h4 : (N : ℝ) * (D + 3 * |β' ^ 2 - β ^ 2| + 4 * ((N : ℝ)⁻¹ * ∑ i, |η' i - η i|)) =
      N * D + 3 * (N * |β' ^ 2 - β ^ 2|) + 4 * ∑ i, |η' i - η i| := by field_simp
  rw [h4]
  linarith [abs_le.1 h2, abs_le.1 h3]

/-- **Exponential concentration of the overlap of the SK model near a point of the replica
symmetric region.** The hypotheses on `β`, `q` and the fields `η` are as in
`exists_forall_site_field_overlap_tail_le`. For every `ε > 0` there are `c > 0`, `C` and `r > 0`,
which depend only on `K, δ, q₀, μ₀, ε`, such that `𝔼 ⟨1{|R₁₂ - q| ≥ ε}⟩ ≤ C exp (- c N)` for the SK
model with every inverse temperature `β'` and all fields `η'` that satisfy
`3 |β'² - β²| + 4 N⁻¹ ∑ i, |η' i - η i| ≤ r`. -/
theorem exists_forall_sk_site_field_overlap_tail_le {K δ q₀ μ₀ ε : ℝ} (hδ : 0 < δ) (hq₀ : 0 < q₀)
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) :
    ∃ c > 0, ∃ C ≥ 0, ∃ r > 0, ∀ {N : ℕ} {β q : ℝ} {η : Fin N → ℝ}, 0 < N → β ^ 2 ≤ K → q₀ ≤ q →
      (N : ℝ)⁻¹ * ∑ i, ∫ z, Real.tanh (β * √q * z + η i) ^ 2 ∂gaussianReal 0 1 = q →
      β ^ 2 * ((N : ℝ)⁻¹ * ∑ i, ∫ z, (1 - Real.tanh (β * √q * z + η i) ^ 2) ^ 2
        ∂gaussianReal 0 1) ≤ 1 - δ →
      μ₀ ≤ (N : ℝ)⁻¹ * ∑ i, (∫ z, Real.tanh (β * √q * z + η i) ∂gaussianReal 0 1) ^ 2 →
      ∀ {β' : ℝ} {η' : Fin N → ℝ},
        3 * |β' ^ 2 - β ^ 2| + 4 * ((N : ℝ)⁻¹ * ∑ i, |η' i - η i|) ≤ r →
      ∫ g : FinPairs N → ℝ, (Measure.pi fun _ : Fin 2 => Measure.count.tilted
          fun σ : Fin N → ℤˣ => H[N; β'; g; σ] + B[η'; σ]).real
            {σ | ε ≤ |O[N; σ 0; σ 1] - q|} ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
        C * Real.exp (-(c * N)) := by
  obtain ⟨κ, hκ, hgap⟩ :=
    exists_pos_eventually_sk_site_field_pair_free_energy_gap_le (K := K) hδ hq₀ hμ₀
  obtain ⟨c, hc, htail⟩ :=
    exists_pos_forall_integral_real_overlap_sub_abs_ge_le hκ hε ((K + κ * ε ^ 2 / 4) / 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hgap (κ * ε ^ 2 / 4) (by positivity))
  refine ⟨c, hc, Real.exp (c * N₀), (Real.exp_pos _).le, κ * ε ^ 2 / 4, by positivity,
    fun {N β q η} hN hK hq hfix hAT hμ β' η' hr => ?_⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [← Real.exp_add]
  rcases le_total N₀ N with hNN | hNN
  · have h1 := htail (hasGaussianLaw_sk_pair_field N ((√N)⁻¹ * β')) (fun σ => ?_)
      (fun σ => B[η'; σ]) q (by
        simp only [Fintype.card_fin]
        refine (hN₀ N hNN hK hq hfix hAT hμ β' η').trans (mul_le_mul_of_nonneg_left ?_ hNR.le)
        linarith)
    · simp only [Fintype.card_fin] at h1
      refine h1.trans (Real.exp_le_exp.2 ?_)
      linarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) N₀)]
    · simp only [sq (_ * _)]
      rw [integral_sk_pair_field_mul_eq_overlap hN, dotProduct_units_cast_self]
      simp only [Fintype.card_fin]
      rw [inv_mul_cancel₀ hNR.ne', one_pow, mul_div_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (by positivity))).trans (div_le_div_of_nonneg_right ?_ zero_le_two)) hNR.le
      have h2 : 0 ≤ (N : ℝ)⁻¹ * ∑ i, |η' i - η i| := by positivity
      linarith [le_abs_self (β' ^ 2 - β ^ 2), abs_nonneg (β' ^ 2 - β ^ 2)]
  · have h1 : c * N ≤ c * N₀ := by gcongr
    exact (integral_real_pi_count_tilted_le_one _).trans (Real.one_le_exp (by linarith))

/-- **Locally uniform exponential concentration of the overlap.** Let `h ≠ 0`, let
`q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition. For every `ε > 0`
there are `c > 0` and `C` such that `𝔼 ⟨1{|R₁₂ - q| ≥ ε}⟩ ≤ C exp (- c (N + 1))` for the SK model
with `N + 1` spins, for every `N` and for all parameters `(β', h')` in a neighbourhood of `(β, h)`.
The overlap `q` is the one at `(β, h)`. -/
theorem exists_eventually_sk_overlap_tail_le_of_almeidaThouless_lt_one {β h q : ℝ} (hh : h ≠ 0)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ C ≥ 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (β, h), ∀ (N : ℕ)
      (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N p.1 p.2 ν 2 →
      ν (fun σ => if ε ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| then 1 else 0) ≤
        C * Real.exp (-(c * (N + 1))) := by
  obtain ⟨c, hc, C, hC, r, hr, htail⟩ := exists_forall_sk_site_field_overlap_tail_le (K := β ^ 2)
    (sub_pos.2 hAT) (hfix ▸ fixedPointMap_pos hh _)
      (sq_pos_of_ne_zero (integral_tanh_ne_zero hh (β * √q))) hε
  have hcont : Tendsto (fun p : ℝ × ℝ => 3 * |p.1 ^ 2 - β ^ 2| + 4 * |p.2 - h|) (𝓝 (β, h))
      (𝓝 0) := by
    have h1 : Continuous fun p : ℝ × ℝ => 3 * |p.1 ^ 2 - β ^ 2| + 4 * |p.2 - h| := by fun_prop
    simpa using h1.tendsto (β, h)
  refine ⟨c, hc, C, hC, (hcont.eventually_le_const hr).mono fun p hp N ν hν => ?_⟩
  have havg (a : ℝ) : ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ _i : Fin (N + 1), a = a := by
    simp [Nat.cast_add_one_ne_zero N]
  have h1 := htail (η := fun _ => h) N.succ_pos le_rfl le_rfl (by rwa [havg])
    (by rw [havg, sub_sub_cancel]) (by rw [havg]) (β' := p.1) (η' := fun _ => p.2)
    (by rwa [havg])
  rw [hν]
  refine (integral_congr_ae (ae_of_all _ fun g => ?_)).trans_le
    (by simpa only [← Finset.mul_sum, Nat.succ_eq_add_one, Nat.cast_add_one] using h1)
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  rfl

end SpinGlasses

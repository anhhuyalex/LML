/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.ReplicaSymmetricFormula
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation

/-!
# Concentration of the overlap near a point of the replica symmetric region

Let `h > 0`, let `q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition.
Then the overlap of two replicas of the SK model is close to `q` up to an exponentially small
probability, with the same constants for all inverse temperatures and fields near `(β, h)`. The
bound for the free energy of two replicas at `(β, h)` is carried to the near points by the Lipschitz
bound `SpinGlasses.abs_integral_log_sum_exp_sk_replicas_sub_le`, which is uniform in the number of
spins.

## Main results

* `SpinGlasses.exists_pos_eventually_sk_pair_free_energy_gap_le_of_almeidaThouless_lt_one`: the
  bound for the free energy of two replicas.
* `SpinGlasses.exists_eventually_sk_overlap_tail_le_of_almeidaThouless_lt_one`: the concentration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace SpinGlasses

/-- **The two-replica free energy gap is small in a neighbourhood of the parameters.** Let `h > 0`,
let `q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition. There is
`κ > 0` such that for every `D > 0`, all large `N` and all `(β', h')` near `(β, h)`, the additional
energy `N κ (R - q)²` increases the mean free energy of two replicas of the SK model at `(β', h')`
by at most `N D`. The neighbourhood does not depend on `N`, because the free energies are Lipschitz
in `β²` and `h`, uniformly in `N`. -/
theorem exists_pos_eventually_sk_pair_free_energy_gap_le_of_almeidaThouless_lt_one {β h q : ℝ}
    (hh : 0 < h) (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ κ > 0, ∀ D > 0, ∀ᶠ x : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 (β, h),
      ∀ H : (Fin x.1 → ℤˣ) → (FinPairs x.1 → ℝ) → ℝ, (∀ σ g, H σ g = (√x.1)⁻¹ * x.2.1 *
        ∑ p : FinPairs x.1, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) →
      ∫ g, Real.log (∑ p : (Fin x.1 → ℤˣ) × (Fin x.1 → ℤˣ), Real.exp (H p.1 g + H p.2 g +
          (x.2.2 * ∑ i, ((p.1 i : ℤ) : ℝ) + x.2.2 * ∑ i, ((p.2 i : ℤ) : ℝ)) +
            x.1 * (κ * ((x.1 : ℝ)⁻¹ * ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ
              fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2)))
          ∂(Measure.pi fun _ : FinPairs x.1 => gaussianReal 0 1) -
        2 * ∫ g, Real.log (∑ σ : Fin x.1 → ℤˣ, Real.exp (H σ g + x.2.2 * ∑ i, ((σ i : ℤ) : ℝ)))
          ∂(Measure.pi fun _ : FinPairs x.1 => gaussianReal 0 1) ≤ x.1 * D := by
  obtain ⟨κ, hκ, hgap⟩ :=
    exists_pos_forall_smart_path_pair_free_energy_gap_le_of_almeidaThouless_lt_one hh.ne' hfix hAT
  refine ⟨κ, hκ, fun D hD => ?_⟩
  have hcont : Tendsto (fun p : ℝ × ℝ => 3 * |p.1 ^ 2 - β ^ 2| + 4 * |p.2 - h|) (𝓝 (β, h))
      (𝓝 0) := by
    have h1 : Continuous fun p : ℝ × ℝ => 3 * |p.1 ^ 2 - β ^ 2| + 4 * |p.2 - h| := by fun_prop
    simpa using h1.tendsto (β, h)
  filter_upwards [((hgap (D / 2) (by positivity)).and (eventually_gt_atTop 0)).prod_mk
    (hcont.eventually_le_const (by positivity : 0 < D / 2))]
  rintro ⟨N, β', h'⟩ ⟨⟨hN₀, hN⟩, hp⟩ H hH
  dsimp only at hN₀ hN hp H hH ⊢
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 := hN₀ 0 (Set.left_mem_Icc.2 (by positivity)) _ fun _ _ => rfl
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at h1
  rw [integral_fun_fst (fun g : FinPairs N → ℝ => Real.log (∑ p : (Fin N → ℤˣ) × (Fin N → ℤˣ),
      Real.exp ((√N)⁻¹ * β *
          ∑ e : FinPairs N, g e * ((p.1 e.val.1 : ℤ) : ℝ) * ((p.1 e.val.2 : ℤ) : ℝ) +
        (√N)⁻¹ * β * ∑ e : FinPairs N, g e * ((p.2 e.val.1 : ℤ) : ℝ) * ((p.2 e.val.2 : ℤ) : ℝ) +
          (h * ∑ i, ((p.1 i : ℤ) : ℝ) + h * ∑ i, ((p.2 i : ℤ) : ℝ)) +
            N * (κ * ((N : ℝ)⁻¹ * ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ
              fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2)))),
    integral_fun_fst (fun g : FinPairs N → ℝ => Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
      ∑ e : FinPairs N, g e * ((σ e.val.1 : ℤ) : ℝ) * ((σ e.val.2 : ℤ) : ℝ) +
        h * ∑ i, ((σ i : ℤ) : ℝ)))), probReal_univ, one_smul, one_smul] at h1
  have h2 := abs_integral_log_sum_exp_sk_replicas_sub_le hN β' β h' h
    (fun (p : (Fin N → ℤˣ) × (Fin N → ℤˣ)) => ![p.1, p.2])
    fun p => N * (κ * ((N : ℝ)⁻¹ * ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ
      fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2)
  have h3 := abs_integral_log_sum_exp_sk_replicas_sub_le hN β' β h' h
    (fun (σ : Fin N → ℤˣ) (_ : Unit) => σ) 0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin,
    ← add_assoc] at h2
  simp only [Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply, add_zero, Fintype.card_unit,
    Nat.cast_one, one_pow, one_mul] at h3
  simp only [hH]
  simp only [← add_assoc] at h1 ⊢
  push_cast at h2
  have h4 := mul_le_mul_of_nonneg_left hp hNR.le
  linarith [abs_le.1 h2, abs_le.1 h3]

/-- **Locally uniform exponential concentration of the overlap.** Let `h > 0`, let
`q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition. For every `ε > 0`
there are `c > 0` and `C` such that `𝔼 ⟨1{|R₁₂ - q| ≥ ε}⟩ ≤ C exp (- c (N + 1))` for the SK model
with `N + 1` spins, for every `N` and for all parameters `(β', h')` in a neighbourhood of `(β, h)`.
The overlap `q` is the one at `(β, h)`. -/
theorem exists_eventually_sk_overlap_tail_le_of_almeidaThouless_lt_one {β h q : ℝ} (hh : 0 < h)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ C ≥ 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (β, h), ∀ (N : ℕ)
      (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N p.1 p.2 ν 2 →
      ν (fun σ => if ε ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| then 1 else 0) ≤
        C * Real.exp (-(c * (N + 1))) := by
  obtain ⟨κ, hκ, hgap⟩ :=
    exists_pos_eventually_sk_pair_free_energy_gap_le_of_almeidaThouless_lt_one hh hfix hAT
  obtain ⟨c, hc, htail⟩ :=
    exists_pos_forall_integral_real_overlap_sub_abs_ge_le hκ hε (β ^ 2 / 2 + 1)
  obtain ⟨s, hs, U, hU, hsU⟩ :=
    eventually_prod_iff.1 (hgap (κ * ε ^ 2 / 2) (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hs
  have hβ : ∀ᶠ p : ℝ × ℝ in 𝓝 (β, h), p.1 ^ 2 / 2 ≤ β ^ 2 / 2 + 1 :=
    ((continuous_fst.pow 2).div_const 2).continuousAt.eventually_le_const (by simp)
  refine ⟨c, hc, Real.exp (c * N₀), (Real.exp_pos _).le, ?_⟩
  filter_upwards [hU, hβ] with p hpU hpβ N ν hν
  let E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N p.1 p.2)
  have hset (g : FinPairs (N + 1) → ℝ) : (∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
      (if ε ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E g))) =
      (Measure.pi fun _ : Fin 2 => Measure.count.tilted (E g)).real
        {σ | ε ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|} := by
    rw [← integral_indicator_one (Set.toFinite _).measurableSet]
    rfl
  rw [hν]
  refine (integral_congr_ae (ae_of_all _ hset)).trans_le ?_
  rw [← Real.exp_add]
  rcases le_total N₀ (N + 1) with hNN | hNN
  · have h1 := htail (hasGaussianLaw_sk_pair_field (N + 1) ((√(N + 1 : ℕ))⁻¹ * p.1))
      (fun σ => ?_) (fun σ => p.2 * ∑ i, ((σ i : ℤ) : ℝ)) q
      (by simpa only [Fintype.card_fin] using hsU (hN₀ _ hNN) hpU _ fun _ _ => rfl)
    · simp only [Fintype.card_fin, Nat.cast_add_one] at h1
      refine h1.trans (Real.exp_le_exp.2 ?_)
      linarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) N₀)]
    · simp only [sq (_ * _)]
      rw [integral_sk_pair_field_mul_eq_overlap N.succ_pos, dotProduct_units_cast_self]
      simp only [Fintype.card_fin]
      rw [inv_mul_cancel₀ (by positivity), one_pow, mul_div_assoc, mul_assoc]
      gcongr
      refine (mul_le_of_le_one_right (by positivity) ?_).trans hpβ
      exact sub_le_self _ (by positivity)
  · have h1 : c * (N + 1) ≤ c * N₀ := by gcongr; exact_mod_cast hNN
    refine le_trans ?_ (Real.one_le_exp (by linarith))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun g => ?_)).trans_eq (by simp)
    have (_ : Fin 2) := isProbabilityMeasure_tilted
      (μ := (Measure.count : Measure (Fin (N + 1) → ℤˣ))) (f := E g) .of_finite
    exact measureReal_le_one

end SpinGlasses

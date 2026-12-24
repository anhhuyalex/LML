/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.RandomFieldReplicaSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFixedPointRS

/-!
# The replica symmetric formula of the SK model with a constant field

Let `q = 𝔼 tanh² (β √q Z + h)`, and assume the de Almeida–Thouless condition
`β² 𝔼 (1 - tanh² (β √q Z + h))² ≤ 1`. This file contains the results for a constant field `h`. They
are special cases of the results in `SiteFieldReplicaSymmetry.lean`, for deterministic fields that
depend on the site, and in `RandomFieldReplicaSymmetry.lean`, for random fields.

For a constant field with a strict inequality there is no error from the law of large numbers. So
the finite-size bound `exists_forall_rsFunctional_sub_le_of_almeidaThouless_lt_one` is explicit, and
it is sharper than the result for random fields.

## Main declarations

* `SpinGlasses.exists_forall_rsFunctional_sub_le_of_almeidaThouless_lt_one`: the error bound for a
  finite system.
* `SpinGlasses.exists_pos_forall_smart_path_pair_free_energy_gap_le_of_almeidaThouless_lt_one`: the
  free energy of two replicas with a reward for the distance of the overlap to `q`.
* `SpinGlasses.exists_forall_smart_path_overlap_tail_le_of_almeidaThouless_lt_one`: the exponential
  concentration of the overlap, uniformly on the smart path.
* `SpinGlasses.tendsto_sk_free_energy_of_almeidaThouless_le_one`: the limit in the closed region,
  for all `β` and `h`.
* `SpinGlasses.tendsto_sk_free_energy_zero_field_of_sq_le_one`: the case `h = 0`, `β² ≤ 1`.

## References

* P. Lopatto, arXiv:2604.11921.
* S. Kusuoka and S. Nakajima, arXiv:2608.23413.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace SpinGlasses

/-- The average over the sites of a constant. -/
private theorem inv_mul_sum_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    (N : ℝ)⁻¹ * ∑ _i : Fin N, c = c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_pos.2 hN).ne']

/-- **The replica symmetric formula with an error bound.** Let `h ≠ 0`, let
`q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition
`β² 𝔼 (1 - tanh² (β √q Z + h))² < 1`. Then there is a constant `L` such
that the mean free energy `F_N` of the SK model satisfies
`RS(β, h, q) - F_N ≤ L (log (N + 1) / (N θ) + θ)` for all `N ≥ 1` and `0 < θ ≤ 1`. This is the case
of a constant field in `exists_forall_site_field_smart_path_gap_le`, at `t = 0`. -/
theorem exists_forall_rsFunctional_sub_le_of_almeidaThouless_lt_one {β h q : ℝ} (hh : h ≠ 0)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ L ≥ 0, ∀ N : ℕ, 0 < N → ∀ θ, 0 < θ → θ ≤ 1 →
      rsFunctional β h q - (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp ((√N)⁻¹ * β *
            (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
              h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
        L * (Real.log (N + 1) / (N * θ) + θ) := by
  obtain ⟨_, -, L, hL, hgap⟩ := exists_forall_site_field_smart_path_gap_le (K := β ^ 2)
    (δ := 1 - β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1)
      (sub_pos.2 hAT) (hfix ▸ fixedPointMap_pos hh _)
      (sq_pos_of_ne_zero (integral_tanh_ne_zero hh (β * √q)))
  refine ⟨L, hL, fun N hN θ hθ hθ1 => ?_⟩
  have h1 := (hgap hN (β := β) (q := q) (η := fun _ => h) le_rfl le_rfl
    (by rwa [inv_mul_sum_const hN]) (by rw [inv_mul_sum_const hN, sub_sub_cancel])
    (by rw [inv_mul_sum_const hN]) 0
    (Set.left_mem_Icc.2 (by positivity)) _ (fun _ _ => rfl) θ hθ hθ1).1
  obtain ⟨φ, -, h0, -, -, -, -, hφ⟩ := exists_sk_smart_path_profile_site_field hN β q
    (hfix ▸ (fixedPointMap_pos hh _).le) fun _ => h
  rw [← hφ 0, h0, inv_mul_sum_const hN, Real.cos_zero, one_pow, mul_one] at h1
  simpa only [rsFunctional_def, ← Finset.mul_sum] using h1

/-- **Two replicas with a reward for the overlap do not gain free energy on the smart path.** Let
`h ≠ 0`, let `q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition
`β² 𝔼 (1 - tanh² (β √q Z + h))² < 1`. There is `κ > 0` such that for every `D > 0` and all large
`N` the additional energy `N κ (R - q)²` increases the mean free energy of two replicas by at most
`N D`, at every angle `0 ≤ t ≤ π / 2` of the smart path. -/
theorem exists_pos_forall_smart_path_pair_free_energy_gap_le_of_almeidaThouless_lt_one
    {β h q : ℝ} (hh : h ≠ 0) (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ κ > 0, ∀ D > 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      ∀ H : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ, (∀ σ ω, H σ ω =
        Real.cos t * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ))) →
      ∫ ω, Real.log (∑ p : (Fin N → ℤˣ) × (Fin N → ℤˣ), Real.exp (H p.1 ω + H p.2 ω +
          (h * ∑ i, ((p.1 i : ℤ) : ℝ) + h * ∑ i, ((p.2 i : ℤ) : ℝ)) +
            N * (κ * ((N : ℝ)⁻¹ * ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ
              fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2)))
          ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1)) -
        2 * ∫ ω, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (H σ ω + h * ∑ i, ((σ i : ℤ) : ℝ)))
          ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤ N * D := by
  obtain ⟨κ, hκ, hgap⟩ := exists_pos_eventually_site_field_smart_path_gap_le (K := β ^ 2)
    (δ := 1 - β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1)
      (sub_pos.2 hAT) (hfix ▸ fixedPointMap_pos hh _)
      (sq_pos_of_ne_zero (integral_tanh_ne_zero hh (β * √q)))
  refine ⟨κ, hκ, fun D hD => ?_⟩
  filter_upwards [hgap D hD, eventually_gt_atTop 0] with N hN' hN t ht H hH
  have h1 := (hN' (β := β) (q := q) (η := fun _ => h) le_rfl le_rfl
    (by rwa [inv_mul_sum_const hN]) (by rw [inv_mul_sum_const hN, sub_sub_cancel])
    (by rw [inv_mul_sum_const hN]) t ht H hH).2
  simpa only [← Finset.mul_sum] using h1

/-- **Exponential concentration of the overlap on the smart path** (Kusuoka–Nakajima, Corollary
3.3). Let `h ≠ 0`, let `q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless
condition `β² 𝔼 (1 - tanh² (β √q Z + h))² < 1`. For every `ε > 0` there are constants `c > 0` and
`C` such that `𝔼 ⟨1{|R - q| ≥ ε}⟩_t ≤ C exp (- c N)` for all `N ≥ 1` and `0 ≤ t ≤ π / 2`. -/
theorem exists_forall_smart_path_overlap_tail_le_of_almeidaThouless_lt_one {β h q : ℝ} (hh : h ≠ 0)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ C ≥ 0, ∀ N : ℕ, 0 < N → ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ),
        (Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ : Fin N → ℤˣ =>
          Real.cos t * ((√N)⁻¹ * β *
            ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ)).real {σ | ε ≤ |(N : ℝ)⁻¹ *
              ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - q|}
        ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤
        C * Real.exp (-(c * N)) := by
  obtain ⟨c, hc, C, hC, htail⟩ := exists_forall_site_field_overlap_tail_le (K := β ^ 2)
    (δ := 1 - β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1)
      (sub_pos.2 hAT) (hfix ▸ fixedPointMap_pos hh _)
      (sq_pos_of_ne_zero (integral_tanh_ne_zero hh (β * √q))) hε
  refine ⟨c, hc, C, hC, fun N hN t ht => ?_⟩
  have h1 := htail hN (β := β) (q := q) (η := fun _ => h) le_rfl le_rfl
    (by rwa [inv_mul_sum_const hN]) (by rw [inv_mul_sum_const hN, sub_sub_cancel])
    (by rw [inv_mul_sum_const hN]) t ht
  simpa only [← Finset.mul_sum] using h1

/-- The mean free energy with a constant field is the case of a point mass as the law of the
field. -/
theorem integral_pi_dirac_prod_sk_free_energy (β h : ℝ) (N : ℕ) :
    ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
        ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))) ∂((Measure.pi fun _ : Fin N => Measure.dirac h).prod
            (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
      ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  rw [Measure.pi_dirac (fun _ : Fin N => h), integral_dirac_prod]
  simp only [Finset.mul_sum]

/-- **The replica symmetric formula of the SK model up to the de Almeida–Thouless line.** Let `β`
and `h` be real numbers, let `q` be a solution of `q = 𝔼 tanh² (β √q Z + h)`, and assume the
condition `β² 𝔼 (1 - tanh² (β √q Z + h))² ≤ 1`. Then the mean free energy of the SK model converges
to the replica symmetric value `log 2 + 𝔼 log cosh (β √q Z + h) + β² (1 - q)² / 4`. This is the case
of a point mass in `tendsto_sk_free_energy_random_field_of_almeidaThouless_le_one`. -/
theorem tendsto_sk_free_energy_of_almeidaThouless_le_one {β h q : ℝ}
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      atTop (𝓝 (rsFunctional β h q)) := by
  simpa only [integral_pi_dirac_prod_sk_free_energy, integral_dirac_prod, rsFunctional_def] using
    tendsto_sk_free_energy_random_field_of_almeidaThouless_le_one (β := β) (q := q)
      (ν := Measure.dirac h) (integrable_dirac (by simp)) (by simpa only [integral_dirac_prod])
        (by simpa only [integral_dirac_prod])

/-- **The SK model without a field for `β² ≤ 1`:** the mean free energy converges to
`log 2 + β² / 4`, the exponential rate of the mean partition function. The critical inverse
temperature is included. -/
theorem tendsto_sk_free_energy_zero_field_of_sq_le_one {β : ℝ} (hβ : β ^ 2 ≤ 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)))
            ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      atTop (𝓝 (Real.log 2 + β ^ 2 / 4)) := by
  have h := tendsto_sk_free_energy_of_almeidaThouless_le_one (β := β) (h := 0) (q := 0)
    (by simp) (by simpa using hβ)
  simpa [rsFunctional_def] using h

end SpinGlasses

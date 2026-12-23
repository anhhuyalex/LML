/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapSecondMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricConvergence

/-!
# The overlaps of the Hopfield model around the replica-symmetric solution

Let `(μ, q, r)` be the solution of the replica-symmetric equations at the load `α = M / N`, and let
`ρ = α (1 - β (1 - q)²) / (1 - β (1 - q))²`. For `M ≤ m⁴ N / (L β)` the mean square distances of
`m_{k₀}`, `R_{1,2}`, `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` and `∑_{k ≠ k₀} m_k²` to `μ`, `q`, `r` and `ρ` are
at most `K / N`. The mean square distances to the means are bounded in `OverlapSecondMoments.lean`,
and the distances of the means to the solution are bounded in `ReplicaSymmetricConvergence.lean`.

## Main results

* `SpinGlasses.exists_const_abs_meanNoiseSq_sub_replicaSymmetric_le`: the mean of `∑_{k ≠ k₀} m_k²`.
* `SpinGlasses.exists_const_overlap_sub_replicaSymmetric_sq_le`: the four mean square distances.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Theorem 10.7.1 and
  Equation (10.98). The book proves the theorem in a larger region.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

universe u v w

/-- If `x (1 - β (1 - q')) = α (1 - q')` holds up to `ε`, and `q'` is close to `q`, then `x` is
close to `α (1 - q) / (1 - β (1 - q))`. -/
private theorem abs_sub_mul_div_le {α β q q' x D₁ B ε δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ : 0 ≤ β) (hx : |x| ≤ B) (hD₁ : 0 < D₁) (hD : D₁ ≤ 1 - β * (1 - q)) (h1 : |q' - q| ≤ δ)
    (h2 : |x * (1 - β * (1 - q')) - α * (1 - q')| ≤ ε) :
    |x - α * (1 - q) / (1 - β * (1 - q))| ≤ (ε + (B * β + 1) * δ) / D₁ := by
  have hDpos := hD₁.trans_le hD
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  have h3 : |x * (1 - β * (1 - q)) - α * (1 - q)| ≤ ε + (B * β + 1) * δ := by
    have e : x * (1 - β * (1 - q)) - α * (1 - q) =
        (x * (1 - β * (1 - q')) - α * (1 - q')) - (x * β + α) * (q' - q) := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add h2 ?_)
    rw [abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) h1 (abs_nonneg _)
      (add_nonneg (mul_nonneg ((abs_nonneg _).trans hx) hβ) zero_le_one)
    rw [abs_mul, abs_of_nonneg hβ, abs_of_nonneg hα]
    exact add_le_add (mul_le_mul_of_nonneg_right hx hβ) hα1
  rw [sub_div' hDpos.ne', abs_div, abs_of_pos hDpos]
  exact div_le_div₀ ((abs_nonneg _).trans h3) h3 hD₁ hD

/-- **The mean of `∑_{k ≠ k₀} m_k²` is within `K / N` of its replica-symmetric value**
`ρ = α (1 - β (1 - q)²) / (1 - β (1 - q))²`, where `α = M / N` and `q` is the overlap of the
replica-symmetric solution. The hypotheses are those of
`exists_const_abs_overlap_sub_replicaSymmetric_le`. -/
theorem exists_const_abs_meanNoiseSq_sub_replicaSymmetric_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {μ q r : ℝ}, IsHopfieldRSSolution (Fintype.card κ / Fintype.card ι) β h m μ q r →
      |hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] -
          Fintype.card κ / Fintype.card ι * (1 - β * (1 - q) ^ 2) / (1 - β * (1 - q)) ^ 2| ≤
        K / Fintype.card ι := by
  obtain ⟨L₀, hL₀, H₀⟩ := exists_const_abs_overlap_sub_replicaSymmetric_le.{u, v, w}
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_abs_noise_equations_le.{u, v, w}
  obtain ⟨L₂, hL₂, H₂⟩ := exists_const_abs_magnetization_sub_le_and_noise_le.{u, v, w}
  obtain ⟨Λ, hΛ, τ, -, H₃⟩ := exists_const_hopfieldRSMap_contraction
  refine ⟨L₀ + L₁ + L₂ + Λ, by linarith, fun {β h m} hβ hh hm hroot => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  obtain ⟨-, -, hC⟩ := H₃ β h m hβ hh.le hm hroot
  obtain ⟨-, K₀, hK₀, H₀⟩ := H₀ hβ hh hm hroot
  obtain ⟨K₁, hK₁, H₁⟩ := H₁ hβ hh hm hroot
  obtain ⟨K₂, hK₂, H₂⟩ := H₂ hm hm le_rfl hβ.le hh hroot
  set D₁ := 1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2))) with hD₁def
  refine ⟨K₀ + (K₁ + ((1 + K₂) * β + 1) * K₀) / |D₁| + 1, by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload μ q r hS
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hload' : ∀ L : ℝ, 0 < L → L ≤ L₀ + L₁ + L₂ + Λ →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι := fun L hL hle =>
    hload.trans (by gcongr)
  obtain ⟨hα1, hreg⟩ := hopfield_load_admissible_of_le_div hΛ (by linarith) hβ hm hm1
    ((div_le_iff₀ hNr).2 hload)
  have hD₁ : 0 < D₁ := ((hC _ (by positivity) hreg).sqrt_div_lt _ (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)])).1
  have hD : D₁ ≤ 1 - β * (1 - q) := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hS.abs_overlap_sub_le).1 hβ0.le
    linarith
  obtain ⟨-, hq, hr⟩ := H₀ k₀ hpiv hind hlaw hN (hload' L₀ (by linarith) (by linarith)) hS
  obtain ⟨e, -⟩ := H₁ k₀ hpiv hind hlaw hN (hload' L₁ (by linarith) (by linarith))
  obtain ⟨-, f⟩ := H₂ k₀ hpiv hind hlaw hN (by
    refine (hload' L₂ (by linarith) (by linarith)).trans ?_
    have h1 : m ^ 4 / (L₂ * β) ≤ m ^ 4 / L₂ :=
      div_le_div_of_nonneg_left (by positivity) (by linarith)
        (le_mul_of_one_le_right (by linarith) hβ.le)
    refine (mul_le_mul_of_nonneg_right h1 hNr.le).trans_eq ?_
    ring)
  obtain ⟨g1, g2, -⟩ := hopfieldGibbs_overlap_parameters_le k₀ hpiv
    (fun q => (hlaw q).aemeasurable) β h (Finset.univ.filter (· ≠ k₀))
  have hB : |hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] -
      hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]| ≤ 1 + K₂ := by
    have h1 : m ^ 2 ≤ 1 := pow_le_one₀ hm.le hm1
    have h2 : K₂ / (Fintype.card ι : ℝ) ≤ K₂ := div_le_self hK₂.le hN1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h1 := abs_sub_mul_div_le (by positivity) hα1 hβ0.le hB hD₁ hD hq e
  have hDne : 1 - β * (1 - q) ≠ 0 := (hD₁.trans_le hD).ne'
  have hid : hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] -
      Fintype.card κ / Fintype.card ι * (1 - β * (1 - q) ^ 2) / (1 - β * (1 - q)) ^ 2 =
      (hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] - r) +
      (hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] -
        hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] -
        Fintype.card κ / Fintype.card ι * (1 - q) / (1 - β * (1 - q))) := by
    rw [hS.variance_eq]
    field_simp
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ((add_le_add hr h1).trans ?_)
  rw [abs_of_pos hD₁]
  have h3 : (K₁ / Fintype.card ι + ((1 + K₂) * β + 1) * (K₀ / Fintype.card ι)) / D₁ =
      (K₁ + ((1 + K₂) * β + 1) * K₀) / D₁ / Fintype.card ι := by ring
  rw [h3, ← add_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hNr.le

/-- The mean square distance to `y` is at most twice the one to `x`, plus `2 (x - y)²`. -/
private theorem integral_integral_sq_sub_le_of_abs_sub_le {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure S}
    [∀ ω, IsProbabilityMeasure (G ω)] {F : Ω → S → ℝ} {x y K K' N : ℝ} (hN : 1 ≤ N)
    (hF : ∀ ω, MemLp (F ω) 2 (G ω))
    (hG : ∀ c, Integrable (fun ω => ∫ s, (F ω s - c) ^ 2 ∂G ω) P)
    (h1 : ∫ ω, ∫ s, (F ω s - x) ^ 2 ∂G ω ∂P ≤ K / N) (h2 : |x - y| ≤ K' / N) :
    ∫ ω, ∫ s, (F ω s - y) ^ 2 ∂G ω ∂P ≤ 2 * (K + K' ^ 2) / N := by
  have hN0 : 0 < N := one_pos.trans_le hN
  have h3 : (x - y) ^ 2 ≤ K' ^ 2 / N := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hN0 (le_self_pow₀ hN two_ne_zero)
  refine (integral_integral_sub_const_sq_le_two_mul hF hG x y).trans ?_
  rw [mul_div_assoc, add_div]
  linarith

/-- **Fluctuations of order `K / N` around the replica-symmetric solution.** There is `L ≥ 1` such
that for `β > 1`, `h > 0` and the positive root `m = tanh (β m + h)` there is `K` with the following
property. Let the pattern `k₀` be identically one and the other entries of the `M` patterns
independent uniform signs, and let `N ≥ 1` and `M ≤ m⁴ N / (L β)`. Let `(μ, q, r)` solve the
replica-symmetric equations at the load `α = M / N` near `(m², m)`, and let
`ρ = α (1 - β (1 - q)²) / (1 - β (1 - q))²`. Under the disorder and the Gibbs measure, each of the
following has a mean square of at most `K / N`:
* `m_{k₀} - μ`;
* `∑_{k ≠ k₀} m_k² - ρ`;
* `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²) - r`;
* `R_{1,2} - q`. -/
theorem exists_const_overlap_sub_replicaSymmetric_sq_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {μ q r : ℝ}, IsHopfieldRSSolution (Fintype.card κ / Fintype.card ι) β h m μ q r →
      ∫ ω, ∫ σ, (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀ - μ) ^ 2
          ∂hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω] ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
              hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2 -
            Fintype.card κ / Fintype.card ι * (1 - β * (1 - q) ^ 2) / (1 - β * (1 - q)) ^ 2) ^ 2
          ∂hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω] ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
              hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
                hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k - r) ^ 2
          ∂(hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω].prod
            hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω]) ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) - q) ^ 2
          ∂(hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω].prod
            hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω]) ∂P ≤ K / Fintype.card ι := by
  obtain ⟨L₀, hL₀, H₀⟩ := exists_const_hopfieldGibbs_overlap_fluctuation_le.{u, v, w}
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_abs_overlap_sub_replicaSymmetric_le.{u, v, w}
  obtain ⟨L₂, hL₂, H₂⟩ := exists_const_abs_meanNoiseSq_sub_replicaSymmetric_le.{u, v, w}
  refine ⟨L₀ + L₁ + L₂, by linarith, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₀, hK₀, H₀⟩ := H₀ hβ hh hm hroot
  obtain ⟨-, K₁, hK₁, H₁⟩ := H₁ hβ hh hm hroot
  obtain ⟨K₂, hK₂, H₂⟩ := H₂ hβ hh hm hroot
  refine ⟨2 * (K₀ + (K₁ + K₂) ^ 2), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload μ q r hS
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hβ0 : 0 < β := one_pos.trans hβ
  have hload' : ∀ L : ℝ, 0 < L → L ≤ L₀ + L₁ + L₂ →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι := fun L hL hle =>
    hload.trans (by gcongr)
  obtain ⟨a1, a2, a3, a4⟩ := H₀ k₀ hpiv hind hlaw hN (hload' L₀ (by linarith) (by linarith))
  obtain ⟨b1, b4, b3⟩ := H₁ k₀ hpiv hind hlaw hN (hload' L₁ (by linarith) (by linarith)) hS
  have b2 := H₂ k₀ hpiv hind hlaw hN (hload' L₂ (by linarith) (by linarith)) hS
  have hle₁ : K₁ / (Fintype.card ι : ℝ) ≤ (K₁ + K₂) / Fintype.card ι := by gcongr; linarith
  have hle₂ : K₂ / (Fintype.card ι : ℝ) ≤ (K₁ + K₂) / Fintype.card ι := by gcongr; linarith
  have hprob (η : ι → κ → ℤˣ) : IsProbabilityMeasure hopfieldGibbs[β, fun _ => h, η] :=
    isProbabilityMeasure_tilted .of_finite
  have hint (Φ : (ι × κ → ℤˣ) → ℝ) : Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv (fun p => (hlaw p).aemeasurable) Φ
  exact ⟨integral_integral_sq_sub_le_of_abs_sub_le hN1 (fun _ => .of_discrete)
      (fun c => hint fun a => ∫ σ, (hopfieldMagnetization (fun i k => a (i, k)) σ k₀ - c) ^ 2
        ∂hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)]) a1 (b1.trans hle₁),
    integral_integral_sq_sub_le_of_abs_sub_le hN1 (fun _ => .of_discrete)
      (fun c => hint fun a => ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
        hopfieldMagnetization (fun i k => a (i, k)) σ k ^ 2 - c) ^ 2
        ∂hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)]) a2 (b2.trans hle₂),
    integral_integral_sq_sub_le_of_abs_sub_le hN1 (fun _ => .of_discrete)
      (fun c => hint fun a => ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
        hopfieldMagnetization (fun i k => a (i, k)) x.1 k *
          hopfieldMagnetization (fun i k => a (i, k)) x.2 k - c) ^ 2
        ∂(hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)].prod
          hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)])) a3 (b3.trans hle₁),
    integral_integral_sq_sub_le_of_abs_sub_le hN1 (fun _ => .of_discrete)
      (fun c => hint fun a => ∫ x, ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) - c) ^ 2
        ∂(hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)].prod
          hopfieldGibbs[β, fun _ => h, fun i k => a (i, k)])) a4 (b4.trans hle₁)⟩

end SpinGlasses

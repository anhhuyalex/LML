/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MulAddBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ExternalFieldSelection
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.NoiseEquationsRate
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricRate
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricStability

/-!
# Convergence of the overlaps of the Hopfield model to the replica-symmetric solution

Let `β > 1`, `h > 0`, `m = tanh (β m + h) > 0` and `M ≤ m⁴ N / (L β)`. Multiply all the patterns
except the first one by `s ∈ [0, 1]`; the Hopfield model is the case `s = 1`. The means `μ_N` of the
magnetization, `q_N` of the overlap of two replicas, `ρ_N` of `∑_{k ≠ k₀} m_k²` and `r_N` of
`∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` satisfy the replica-symmetric equations with the coupling `b = β s²`
and with error `K / N` (`exists_const_abs_scaled_mean_sub_integral_tanh_le`,
`exists_const_abs_scaled_noise_equations_le`). Those equations have exactly one solution near
`(m², m)`, and the solution is stable, so `(μ_N, q_N, ρ_N, r_N)` is close to the solution as soon as
it lies in the rectangle where the map contracts. Theorem 4.4.4 of the book puts it there for large
`N`. All constants are uniform in `s`.

## Main results

* `SpinGlasses.exists_const_abs_scaled_magnetization_sub_le_and_noise_le`: the first localization of
  the averages.
* `SpinGlasses.exists_const_abs_scaled_overlap_sub_replicaSymmetric_le`: `(μ_N, q_N, ρ_N, r_N)` is
  within `K / N` of the solution at load `M / N`, uniformly in `s`.
* `SpinGlasses.exists_const_abs_overlap_sub_replicaSymmetric_le`: the case `s = 1`.
* `SpinGlasses.exists_const_tendsto_overlap_replicaSymmetric`: if `M / N → α`, then
  `(μ_N, q_N, r_N)` converges to the solution at load `α`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Sections 4.4-4.6.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 10.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function Filter
open Submodule (orthogonalScaling)
open scoped Topology

namespace SpinGlasses

universe u v w

/-- Outside the event `ρ₀ ≤ dist v (m e_{k₀})`, the coordinate `v k₀` is within `ρ₀` of `m` and the
other coordinates have square sum at most `ρ₀²`; on the event, trivial bounds hold, for a point `v`
with coordinates in `[-1, 1]`. -/
private theorem coordinate_bounds {κ : Type v} [Fintype κ] [DecidableEq κ] (k₀ : κ) {m ρ₀ : ℝ}
    (hm : 0 < m) (hm1 : m ≤ 1) (hρ₀ : 0 ≤ ρ₀) {v : EuclideanSpace ℝ κ} (hv : ∀ k, |v k| ≤ 1) :
    |v k₀ - m| ≤ ρ₀ + 2 * {v | ρ₀ ≤ dist v
        (m • EuclideanSpace.single k₀ (1 : ℝ))}.indicator 1 v ∧
      ∑ k ∈ Finset.univ.filter (· ≠ k₀), v k ^ 2 ≤ ρ₀ ^ 2 + Fintype.card κ *
        {v | ρ₀ ≤ dist v (m • EuclideanSpace.single k₀ (1 : ℝ))}.indicator 1 v := by
  set A := {v : EuclideanSpace ℝ κ | ρ₀ ≤ dist v (m • EuclideanSpace.single k₀ (1 : ℝ))}
  by_cases hA : v ∈ A
  · simp only [Set.indicator_of_mem hA, Pi.one_apply, mul_one]
    refine ⟨?_, ?_⟩
    · have := abs_le.1 (hv k₀)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · calc _ ≤ ∑ k ∈ Finset.univ.filter (· ≠ k₀), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => (sq_le_one_iff_abs_le_one _).2 (hv k)
        _ ≤ Fintype.card κ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_le_univ _
        _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
  · simp only [Set.indicator_of_notMem hA, mul_zero, add_zero]
    have hlt : ‖v - m • EuclideanSpace.single k₀ (1 : ℝ)‖ ≤ ρ₀ := by
      rw [← dist_eq_norm]
      exact (not_le.1 hA).le
    refine ⟨?_, ?_⟩
    · have h2 := (PiLp.norm_apply_le (v - m • EuclideanSpace.single k₀ (1 : ℝ)) k₀).trans hlt
      simpa [Real.norm_eq_abs] using h2
    · refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hlt 2)
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum fun k hk => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _)
      simp [(Finset.mem_filter.1 hk).2]

/-- For random probability measures `G ω`, `|𝔼 ∫ f ω ∂(G ω) - m| ≤ 𝔼 ∫ |f ω - m| ∂(G ω)`. -/
private theorem abs_integral_integral_sub_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)]
    {f : Ω → X → ℝ} {m : ℝ} (hf : ∀ ω, Integrable (f ω) (G ω))
    (hF : Integrable (fun ω => ∫ σ, f ω σ ∂G ω) P)
    (hm : Integrable (fun ω => ∫ σ, |f ω σ - m| ∂G ω) P) :
    |∫ ω, ∫ σ, f ω σ ∂G ω ∂P - m| ≤ ∫ ω, ∫ σ, |f ω σ - m| ∂G ω ∂P := by
  have h1 (ω : Ω) : ∫ σ, (f ω σ - m) ∂G ω = ∫ σ, f ω σ ∂G ω - m := by
    rw [integral_sub (hf ω) (integrable_const _)]
    simp
  have h2 : ∫ ω, ∫ σ, f ω σ ∂G ω ∂P - m = ∫ ω, ∫ σ, (f ω σ - m) ∂G ω ∂P := by
    simp only [h1]
    rw [integral_sub hF (integrable_const _)]
    simp
  rw [h2]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hm (ae_of_all _ fun ω => abs_integral_le_integral_abs))

/-- The bounds of `coordinate_bounds` for the magnetization, in which the event concerns the point
`S (S (m(σ)))`: the map `S` fixes the coordinate `k₀` and multiplies the others by `s`. -/
private theorem magnetization_bounds {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (k₀ : κ) {m ρ₀ s : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hρ₀ : 0 ≤ ρ₀) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) :
    |hopfieldMagnetization η σ k₀ - m| ≤ ρ₀ + 2 * {σ | ρ₀ ≤ dist
        (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
          (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s (hopfieldMagnetization η σ)))
        (m • EuclideanSpace.single k₀ (1 : ℝ))}.indicator 1 σ ∧
      s ^ 4 * ∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization η σ k ^ 2 ≤
        ρ₀ ^ 2 + Fintype.card κ * {σ | ρ₀ ≤ dist
          (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
            (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
              (hopfieldMagnetization η σ)))
          (m • EuclideanSpace.single k₀ (1 : ℝ))}.indicator 1 σ := by
  have hv (k : κ) : (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
    (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
      (hopfieldMagnetization η σ)) : EuclideanSpace ℝ κ) k =
      if k = k₀ then hopfieldMagnetization η σ k else s ^ 2 * hopfieldMagnetization η σ k := by
    simp only [Submodule.orthogonalScaling_single_apply]
    split_ifs
    · rfl
    · ring
  have h1 (k : κ) := abs_hopfieldMagnetization_apply_le_one η σ k
  obtain ⟨b1, b2⟩ := coordinate_bounds k₀ hm hm1 hρ₀ (v :=
    orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
    (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (hopfieldMagnetization η σ))) fun k => by
      rw [hv]
      split_ifs
      · exact h1 k
      · rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs0 hs1)).trans (h1 k)
  rw [hv, ite_eq_left rfl] at b1
  refine ⟨b1, le_of_eq_of_le ?_ b2⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hv, ite_eq_right (Finset.mem_filter.1 hk).2]
  ring

/-- The first localization for a random probability measure `G` on the spins that puts the point
`S (S (m(σ)))` near `m e_{k₀}`, up to a small mean mass. -/
private theorem abs_magnetization_sub_le_and_noise_le {Ω : Type w} {ι : Type u} {κ : Type v}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hζ : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.val) P)
    (G : (ι × κ → ℤˣ) → Measure (ι → ℤˣ)) [∀ a, IsProbabilityMeasure (G a)] {m ρ₀ s ε : ℝ}
    (hm : 0 < m) (hm1 : m ≤ 1) (hρ₀ : 0 ≤ ρ₀) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hN : 1 ≤ (Fintype.card ι : ℝ)) (hκ : (Fintype.card κ : ℝ) ≤ Fintype.card ι)
    (hA : Fintype.card ι * ∫ ω, (G fun p => ζ p ω).real {σ | ρ₀ ≤ dist
      (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
          (hopfieldMagnetization (fun i l => ζ (i, l) ω) σ)))
      (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤ ε) :
    |∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀ ∂(G fun p => ζ p ω) ∂P - m| ≤
        ρ₀ + 2 * ε ∧
      s ^ 4 * ∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2 ∂(G fun p => ζ p ω) ∂P ≤
        ρ₀ ^ 2 + 2 * ε := by
  have hI (F : (ι × κ → ℤˣ) → ℝ) : Integrable (fun ω => F fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv hζ F
  have hG0 : 0 ≤ ∫ ω, (G fun p => ζ p ω).real {σ | ρ₀ ≤ dist
      (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
          (hopfieldMagnetization (fun i l => ζ (i, l) ω) σ)))
      (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P := integral_nonneg fun ω => measureReal_nonneg
  have hε : 0 ≤ ε := (mul_nonneg (Nat.cast_nonneg _) hG0).trans hA
  have hmean {f : Ω → (ι → ℤˣ) → ℝ} {a b : ℝ} := integral_integral_le_add_mul_measureReal
    (P := P) (κ := fun ω => G fun p => ζ p ω) (f := f) (a := a) (b := b)
    (fun ω => (Set.toFinite _).measurableSet.nullMeasurableSet)
    (hI fun a => (G a).real {σ | ρ₀ ≤ dist
      (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
          (hopfieldMagnetization (fun i l => a (i, l)) σ)))
      (m • EuclideanSpace.single k₀ (1 : ℝ))})
  have hb (ω : Ω) := magnetization_bounds k₀ hm hm1 hρ₀ hs0 hs1 fun i l => ζ (i, l) ω
  constructor
  · refine (abs_integral_integral_sub_le (fun _ => .of_finite)
      (hI fun a => ∫ σ, hopfieldMagnetization (fun i l => a (i, l)) σ k₀ ∂G a)
      (hI fun a => ∫ σ, |hopfieldMagnetization (fun i l => a (i, l)) σ k₀ - m| ∂G a)).trans
      ((hmean (fun _ _ => abs_nonneg _) fun ω σ => (hb ω σ).1).trans ?_)
    linarith [mul_le_mul_of_nonneg_right hN hG0]
  · simp only [← integral_const_mul]
    refine (hmean (fun _ _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) fun ω σ => (hb ω σ).2).trans ?_
    linarith [mul_le_mul_of_nonneg_right hκ hG0]

/-- **First localization of the averages, uniformly in a scaling of the patterns.** For
`0 < ρ₀ ≤ m` and a load `M ≤ N ρ₀² m² / L`, let all the patterns except `k₀` be multiplied by
`s ∈ [0, 1]`. Then the mean magnetization along the pattern `k₀` is within `ρ₀ + K / N` of `m`, and
`s⁴` times the mean square sum of the other overlaps is at most `ρ₀² + K / N`. The constant `K` does
not depend on `s`. For `s = 1` this is Theorem 4.4.4 of Talagrand's book, averaged. -/
theorem exists_const_abs_scaled_magnetization_sub_le_and_noise_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∀ {β h : ℝ}, 1 ≤ β → 0 < h →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      |∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀
        ∂scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω] ∂P - m| ≤ ρ₀ + K / Fintype.card ι ∧
      s ^ 4 * ∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2
        ∂scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω] ∂P ≤ ρ₀ ^ 2 + K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ :=
    exists_const_integral_measureReal_magnetizationGibbs_notNear_le.{u, v, w}
  refine ⟨L, hL, fun {m ρ₀} hm hρ₀ hρm {β h} hβ hh hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H hm hρ₀ hρm hβ hh hroot
  refine ⟨8 * K ^ 3, by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hload s hs0 hs1
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hκ := le_of_le_mul_div (by linarith) hL (pow_le_one₀ hρ₀.le (hρm.trans hm1))
    (sq_nonneg m) (pow_le_one₀ hm.le hm1) hload
  have hprob (a : ι × κ → ℤˣ) : IsProbabilityMeasure hopfieldRowGibbs[ι, β, fun _ : ι => h,
      fun i => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
          (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))] :=
    isProbabilityMeasure_tilted .of_finite
  have hB : MeasurableSet {x : EuclideanSpace ℝ κ | ρ₀ ≤ dist
      (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s x)
      (m • EuclideanSpace.single k₀ (1 : ℝ))} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hA := H k₀ hζ hN hload hs0 hs1
  simp only [hopfieldMagnetizationGibbs_map_eq_map_spin,
    map_measureReal_apply (measurable_of_finite _) hB, preimage_ofPred_eq] at hA
  have key := abs_magnetization_sub_le_and_noise_le k₀ hζ.apply_pivot hζ.aemeasurable
    (fun a => hopfieldRowGibbs[ι, β, fun _ : ι => h,
      fun i => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
          (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))]) hm hm1 hρ₀.le
    hs0 hs1 hN1 hκ (ε := 4 * K ^ 3 / Fintype.card ι) (by
      refine (mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left
        (Real.exp_neg_le_natCast_div_pow (by positivity) 2) hK.le))
        (Nat.cast_nonneg _)).trans_eq ?_
      field_simp
      norm_num)
  rwa [show 2 * (4 * K ^ 3 / Fintype.card ι) = 8 * K ^ 3 / Fintype.card ι by ring] at key

/-- The choice of the radius `ρ₀ = m / √(C₀ β)`, `C₀ = 6400 + 2 Λ`, in the first localization: the
rectangle of height `τ ≥ √(β / Λ) m` contains the averages as soon as `K / N ≤ δ`. -/
private theorem exists_radius {Λ β m τ : ℝ} (hΛ : 1 ≤ Λ) (hβ : 1 < β) (hm : 0 < m)
    (hτ : √(β / Λ) * m ≤ τ) :
    ∃ ρ₀ δ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ m ∧ ρ₀ ^ 2 = m ^ 2 / ((6400 + 2 * Λ) * β) ∧ 0 < δ ∧
      ρ₀ + δ ≤ m / 40 ∧ ∀ r, r ≤ ρ₀ ^ 2 + δ → β * √r ≤ τ := by
  have hβ0 : 0 < β := by linarith
  have hsq : (m / √((6400 + 2 * Λ) * β)) ^ 2 = m ^ 2 / ((6400 + 2 * Λ) * β) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have h80 : 80 ≤ √((6400 + 2 * Λ) * β) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := mul_le_mul_of_nonneg_left hβ.le (by positivity : 0 ≤ 6400 + 2 * Λ)
    linarith
  have hρ : m / √((6400 + 2 * Λ) * β) ≤ m / 80 := by gcongr
  refine ⟨m / √((6400 + 2 * Λ) * β), min (m / 80) (m ^ 2 / (2 * Λ * β)),
    div_pos hm (by linarith), by linarith, hsq, by positivity, ?_, fun r hr => ?_⟩
  · linarith [min_le_left (m / 80) (m ^ 2 / (2 * Λ * β))]
  · have hle : r ≤ m ^ 2 / (Λ * β) := by
      refine hr.trans ?_
      have e1 : m ^ 2 / ((6400 + 2 * Λ) * β) ≤ m ^ 2 / (2 * Λ * β) := by
        gcongr
        linarith
      have e2 : m ^ 2 / (2 * Λ * β) + m ^ 2 / (2 * Λ * β) = m ^ 2 / (Λ * β) := by
        field_simp
        norm_num
      rw [hsq]
      linarith [min_le_right (m / 80) (m ^ 2 / (2 * Λ * β))]
    refine le_trans ?_ hτ
    calc β * √r ≤ β * √(m ^ 2 / (Λ * β)) := by gcongr
      _ = √(β ^ 2 * (m ^ 2 / (Λ * β))) := by
          rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ0.le]
      _ = √(β / Λ * m ^ 2) := by
          congr 1
          field_simp
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hm.le]

/-- The variance `b² y` of the Gaussian field is written as in the replica-symmetric equations. -/
private theorem add_sqrt_sq_mul_mul {b : ℝ} (hb : 0 ≤ b) (x y z : ℝ) :
    x + √(b ^ 2 * y) * z = b * √y * z + x := by
  rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb, add_comm]

/-- One constant for the bound `a b / N` of large systems, and for the trivial bound `c N` of the
systems with `K / N > δ`. -/
private theorem mul_div_le_and_mul_le {a b c K δ N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hδ : 0 < δ) (hN : 0 < N) :
    a * (b / N) ≤ (a * b + c * (K / δ) ^ 2) / N ∧
      (δ < K / N → c * N ≤ (a * b + c * (K / δ) ^ 2) / N) := by
  rw [mul_div_assoc', add_div]
  refine ⟨le_add_of_nonneg_right (by positivity), fun h => ?_⟩
  have h1 : N ≤ K / δ := by
    rw [le_div_iff₀ hδ, mul_comm]
    exact ((lt_div_iff₀ hN).1 h).le
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [mul_div_assoc]
  gcongr
  rw [le_div_iff₀ hN, ← sq]
  gcongr

/-- Trivial bounds for the distance to the solution, for small systems. -/
private theorem abs_sub_le_add_mul {α β b h m τ μ q r μ' q' ρ' r' N : ℝ} (hα : 0 ≤ α)
    (hα1 : α ≤ 1) (hC : IsHopfieldRSContraction α β b h m τ)
    (hS : IsHopfieldRSSolution α β b h m μ q r) (hN : 1 ≤ N) (hμ : |μ'| ≤ 1) (hq : |q'| ≤ 1)
    (hr : 0 ≤ r') (hrρ : r' ≤ ρ') (hρ : ρ' ≤ N) {D : ℝ}
    (hD : D = 1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2)))) :
    |μ' - μ| ≤ (2 + 1 / D ^ 2) * N ∧ |q' - q| ≤ (2 + 1 / D ^ 2) * N ∧
      |ρ' - α * (1 - b * (1 - q) ^ 2) / (1 - b * (1 - q)) ^ 2| ≤ (2 + 1 / D ^ 2) * N ∧
      |r' - r| ≤ (2 + 1 / D ^ 2) * N := by
  have hμ1 : |μ| ≤ 1 := by
    rw [← hS.magnetization_eq]
    exact abs_integral_le_of_forall_abs_le _ fun z => (Real.abs_tanh_lt_one _).le
  have h1 := abs_le.1 hμ1
  have h2 := abs_le.1 hμ
  have h3 := abs_le.1 hq
  have h4 := hS.overlap_mem_Icc
  have h5 := hS.variance_nonneg hα
  obtain ⟨h6, h7, h8⟩ := hS.variance_le hα hα1 hC
  rw [← hD] at h6 h8
  have h9 : 1 / D ^ 2 ≤ 1 / D ^ 2 * N := le_mul_of_one_le_right (by positivity) hN
  have h10 : 0 ≤ 1 / D ^ 2 := by positivity
  rw [add_mul]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith [h4.2], by linarith [h4.1]⟩,
    abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **From the equations and the first localization to the solution**, for four numbers
`(μ', q', ρ', r')`. The radius `ρ₀` is chosen before the constants `K₀` of the equations and `K₂` of
the localization. The constant `K` does not depend on the load, on `s` or on `N`. -/
private theorem exists_radius_forall_exists_const_abs_sub_le {Λ β h m τ : ℝ} (hΛ : 1 ≤ Λ)
    (hβ : 1 < β) (hm : 0 < m) (hτ : √(β / Λ) * m ≤ τ) (hτβ : τ ≤ β) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ m ∧ ρ₀ ^ 2 = m ^ 2 / ((6400 + 2 * Λ) * β) ∧
      ∀ {K₀ K₂ : ℝ}, 0 < K₀ → 0 < K₂ → ∃ K : ℝ, 0 < K ∧
      ∀ {α s b μ q r μ' q' ρ' r' N : ℝ}, 0 ≤ α → α ≤ 1 → IsHopfieldRSContraction α β b h m τ →
      IsHopfieldRSSolution α β b h m μ q r → b = β * s ^ 2 → 1 ≤ N → |μ'| ≤ 1 → |q'| ≤ 1 →
      0 ≤ r' → r' ≤ ρ' → ρ' ≤ N → |μ' - m| ≤ ρ₀ + K₂ / N → s ^ 4 * ρ' ≤ ρ₀ ^ 2 + K₂ / N →
      |μ' - ∫ g, Real.tanh (β * μ' + h + √(b ^ 2 * r') * g) ∂gaussianReal 0 1| ≤ K₀ / N →
      |q' - ∫ g, Real.tanh (β * μ' + h + √(b ^ 2 * r') * g) ^ 2 ∂gaussianReal 0 1| ≤ K₀ / N →
      |(ρ' - r') * (1 - b * (1 - q')) - α * (1 - q')| ≤ K₀ / N →
      |r' * (1 - b * (1 - q')) ^ 2 - α * q'| ≤ K₀ / N →
      |μ' - μ| ≤ K / N ∧ |q' - q| ≤ K / N ∧
        |ρ' - α * (1 - b * (1 - q) ^ 2) / (1 - b * (1 - q)) ^ 2| ≤ K / N ∧ |r' - r| ≤ K / N := by
  obtain ⟨ρ₀, δ, hρ₀, hρm, hρsq, hδ, hρδ, hrad⟩ := exists_radius hΛ hβ hm hτ
  refine ⟨ρ₀, hρ₀, hρm, hρsq, fun {K₀ K₂} hK₀ hK₂ => ?_⟩
  obtain ⟨C, hCpos, hstab⟩ := IsHopfieldRSContraction.exists_const_abs_sub_le (h := h) hβ hm hτβ
  obtain ⟨D, hD⟩ : ∃ D, D = 1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2))) := ⟨_, rfl⟩
  refine ⟨C * K₀ + (2 + 1 / D ^ 2) * (K₂ / δ) ^ 2, by positivity, ?_⟩
  intro α s b μ q r μ' q' ρ' r' N hα hα1 hC hS hb hN g0 g4 g1 g2 g3 f1 f2 e1 e2 e3 e4
  have hb0 := hC.coupling_mem.1
  have hfin := mul_div_le_and_mul_le (a := C) (b := K₀) (c := 2 + 1 / D ^ 2) (K := K₂)
    hCpos.le hK₀.le (by positivity) hδ (one_pos.trans_le hN)
  rcases le_or_gt (K₂ / N) δ with hle | hlt
  · have hmem := abs_le.1 (f1.trans (by linarith : ρ₀ + K₂ / N ≤ m / 40))
    simp only [add_sqrt_sq_mul_mul hb0] at e1 e2
    have hτle {y : ℝ} (hy : s ^ 4 * y ≤ ρ₀ ^ 2 + K₂ / N) : b * √y ≤ τ := by
      have h1 := hrad _ (hy.trans (add_le_add le_rfl hle))
      rwa [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), ← mul_assoc, ← hb] at h1
    obtain ⟨s1, s2, s3, s4⟩ := hstab hα hα1 hC hS g1 g2 g4 ⟨⟨by linarith, by positivity⟩,
      by linarith, hτle ((mul_le_mul_of_nonneg_left g2 (by positivity)).trans f2)⟩
      ((hτle f2).trans hτβ) e1 e2 e3 e4
    exact ⟨s1.trans hfin.1, s2.trans hfin.1, s3.trans hfin.1, s4.trans hfin.1⟩
  · obtain ⟨s1, s2, s3, s4⟩ := abs_sub_le_add_mul hα hα1 hC hS hN g0 g4 g1 g2 g3 hD
    have h1 := hfin.2 hlt
    exact ⟨s1.trans h1, s2.trans h1, s3.trans h1, s4.trans h1⟩

/-- For scaled patterns and `M ≤ N`, the means `μ_N` of `m_{k₀}`, `q_N` of `R_{1,2}`, `ρ_N` of
`∑_{k ≠ k₀} m_k²` and `r_N` of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` satisfy `|μ_N| ≤ 1`, `|q_N| ≤ 1` and
`0 ≤ r_N ≤ ρ_N ≤ N`. -/
private theorem scaled_overlap_parameters_mem {Ω : Type w} {ι : Type u} {κ : Type v}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hm : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.val) P)
    (hκ : Fintype.card κ ≤ Fintype.card ι) (β h s : ℝ) :
    |∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀
        ∂scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω] ∂P| ≤ 1 ∧
      0 ≤ ∫ ω, ∫ x, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
            hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k
        ∂(scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω].prod
          scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω]) ∂P ∧
      ∫ ω, ∫ x, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
            hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k
        ∂(scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω].prod
          scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω]) ∂P ≤
        ∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2
        ∂scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω] ∂P ∧
      ∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2
        ∂scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω] ∂P ≤ Fintype.card ι ∧
      |∫ ω, ∫ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
        ∂(scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω].prod
          scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω]) ∂P| ≤ 1 := by
  have hprob (a : ι × κ → ℤˣ) : IsProbabilityMeasure hopfieldRowGibbs[ι, β, fun _ : ι => h,
      fun i => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
          (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))] :=
    isProbabilityMeasure_tilted .of_finite
  obtain ⟨g1, g2, g3, g4⟩ := integral_integral_overlap_parameters_le k₀ hpiv hm
    (fun a => hopfieldRowGibbs[ι, β, fun _ : ι => h,
      fun i => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
          (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))])
    (Finset.univ.filter (· ≠ k₀))
  exact ⟨abs_integral_le_of_forall_abs_le _ fun ω => have := hprob fun p => ζ p ω
    abs_integral_le_of_forall_abs_le _ fun σ =>
      abs_hopfieldMagnetization_apply_le_one (fun i k => ζ (i, k) ω) σ k₀, g1, g2,
    g3.trans (Nat.cast_le.2 ((Finset.card_le_univ _).trans hκ)), g4⟩

/-- **The overlaps are within `K / N` of the replica-symmetric solution, uniformly in a scaling of
the patterns.** There is a universal `L ≥ 1` such that, for `β > 1`, `h > 0` and the positive root
`m = tanh (β m + h)`, the replica-symmetric equations have exactly one solution near `(m², m)` at
every load `α ∈ [0, m⁴ / (L β)]` and every coupling `b ∈ [0, β]`, and there is `K > 0` with the
following property. Let the pattern `k₀` be identically one and the other entries of the `M`
patterns independent uniform signs, let `N ≥ 1` be the number of sites and `M ≤ m⁴ N / (L β)`.
Multiply all the patterns except `k₀` by `s ∈ [0, 1]` and let `b = β s²`. Then the means of
`m_{k₀}`, `R_{1,2}`, `∑_{k ≠ k₀} m_k²` and `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` are within `K / N` of `μ`,
`q`, `ρ = α (1 - b (1 - q)²) / (1 - b (1 - q))²` and `r`, for the solution `(μ, q, r)` at the load
`α = M / N` and the coupling `b`. The constant `K` does not depend on `s`. -/
theorem exists_const_abs_scaled_overlap_sub_replicaSymmetric_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      (∀ α : ℝ, 0 ≤ α → α ≤ m ^ 4 / (L * β) → ∀ b ∈ Icc 0 β,
        ∃! x : ℝ × ℝ × ℝ, IsHopfieldRSSolution α β b h m x.1 x.2.1 x.2.2) ∧
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ {b μ q r : ℝ}, b = β * s ^ 2 →
      IsHopfieldRSSolution (Fintype.card κ / Fintype.card ι) β b h m μ q r →
      |∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀
        ∂scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω] ∂P - μ| ≤ K / Fintype.card ι ∧
      |∫ ω, ∫ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
        ∂(scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω].prod
          scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω]) ∂P - q| ≤ K / Fintype.card ι ∧
      |∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2
        ∂scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω] ∂P -
          Fintype.card κ / Fintype.card ι * (1 - b * (1 - q) ^ 2) / (1 - b * (1 - q)) ^ 2| ≤
        K / Fintype.card ι ∧
      |∫ ω, ∫ x, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
            hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k
        ∂(scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω].prod
          scaledHopfieldGibbs[ι, β, h, k₀, s; ζ, ω]) ∂P - r| ≤ K / Fintype.card ι := by
  obtain ⟨L₀, hL₀, H₀⟩ := exists_const_abs_scaled_mean_sub_integral_tanh_le.{u, v, w}
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_abs_scaled_noise_equations_le.{u, v, w}
  obtain ⟨L₂, hL₂, H₂⟩ := exists_const_abs_scaled_magnetization_sub_le_and_noise_le.{u, v, w}
  obtain ⟨Λ, hΛ, τ, -, H₃⟩ := exists_const_hopfieldRSMap_contraction
  have hp : 0 ≤ (6400 + 2 * Λ) * L₂ := by positivity
  have hΛL : Λ ≤ L₀ + L₁ + (6400 + 2 * Λ) * L₂ := by
    linarith [mul_le_mul_of_nonneg_left hL₂ (by positivity : 0 ≤ 6400 + 2 * Λ)]
  refine ⟨L₀ + L₁ + (6400 + 2 * Λ) * L₂, by linarith, fun {β h m} hβ hh hm hroot => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  obtain ⟨hτ, hτβ, hC⟩ := H₃ β h m hβ hh.le hm hroot
  have hadm {α : ℝ} (hα : α ≤ m ^ 4 / ((L₀ + L₁ + (6400 + 2 * Λ) * L₂) * β)) :=
    hopfield_load_admissible_of_le_div hΛ hΛL hβ hm hm1 hα
  refine ⟨fun α hα hα' b hb => (hC α hα (hadm hα').2 b hb).existsUnique_isHopfieldRSSolution hm hm1
    (le_trans (by positivity) hτ), ?_⟩
  obtain ⟨ρ₀, hρ₀, hρm, hρsq, H₄⟩ :=
    exists_radius_forall_exists_const_abs_sub_le (h := h) hΛ hβ hm hτ hτβ
  obtain ⟨K₀, hK₀, H₀⟩ := H₀ hβ hh hm hroot
  obtain ⟨K₁, hK₁, H₁⟩ := H₁ hβ hh hm hroot
  obtain ⟨K₂, hK₂, H₂⟩ := H₂ hm hρ₀ hρm hβ.le hh hroot
  obtain ⟨K, hK, H₄⟩ := H₄ (add_pos hK₀ hK₁) hK₂
  refine ⟨K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hload s hs0 hs1 b μ q r hb hS
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  obtain ⟨hα1, hreg⟩ := hadm ((div_le_iff₀ hNr).2 hload)
  have hCα := hC _ (by positivity) hreg b
    ⟨hb ▸ by positivity, hb ▸ mul_le_of_le_one_right hβ0.le (pow_le_one₀ hs0 hs1)⟩
  have hmono {L : ℝ} (hL : 0 < L) (hL' : L ≤ _) := hopfield_load_mono hL hL' hβ0 hNr.le hload
  obtain ⟨e1, e2⟩ := H₀ k₀ hζ hN (hmono (by positivity) (by linarith)) hs0 hs1 hb
    rfl rfl rfl
  obtain ⟨e3, e4⟩ := H₁ k₀ hζ hN (hmono (by positivity) (by linarith)) hs0 hs1 hb
    rfl rfl rfl
  obtain ⟨f1, f2⟩ := H₂ k₀ hζ hN (by
    rw [hρsq]
    refine (hmono (L := (6400 + 2 * Λ) * L₂) (by positivity) (by linarith)).trans_eq ?_
    field_simp) hs0 hs1
  obtain ⟨g0, g1, g2, g3, g4⟩ := scaled_overlap_parameters_mem k₀ hζ.apply_pivot
    hζ.aemeasurable (Nat.cast_le.1 ((div_le_one hNr).1 hα1)) β h s
  have hK01 {a : ℝ} (ha : a ≤ K₀ + K₁) : a / Fintype.card ι ≤ (K₀ + K₁) / Fintype.card ι :=
    div_le_div_of_nonneg_right ha hNr.le
  have h0 := hK01 (le_add_of_nonneg_right hK₁.le)
  have h1 := hK01 (le_add_of_nonneg_left hK₀.le)
  exact H₄ (by positivity) hα1 hCα hS hb (Nat.one_le_cast.2 hN) g0 g4 g1 g2 g3 f1 f2
    (e1.trans h0) (e2.trans h0) (e3.trans h1) (e4.trans h1)

/-- **The overlaps of the Hopfield model are within `K / N` of the replica-symmetric solution.**
There is a universal `L ≥ 1` such that, for `β > 1`, `h > 0` and the positive root
`m = tanh (β m + h)`, the replica-symmetric equations have exactly one solution near `(m², m)` at
every load `α ∈ [0, m⁴ / (L β)]`, and there is `K > 0` with the following property. For the pattern
array on `ι × κ` (pattern `k₀` all ones, the other entries independent uniform signs) with
`M ≤ m⁴ N / (L β)`, `N = card ι ≥ 1` and `M = card κ`, the magnetization `μ_N = ν(m_{k₀})`, the
overlap `q_N = ν(R_{1,2})` and the noise overlap `r_N = ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²))` are within
`K / N` of the solution `(μ, q, r)` at load `M / N`, and `ρ_N = ν(∑_{k ≠ k₀} m_k²)` is within
`K / N` of `α (1 - β (1 - q)²) / (1 - β (1 - q))²`, `α = M / N`. This is the case `s = 1` of
`exists_const_abs_scaled_overlap_sub_replicaSymmetric_le`. -/
theorem exists_const_abs_overlap_sub_replicaSymmetric_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      (∀ α : ℝ, 0 ≤ α → α ≤ m ^ 4 / (L * β) →
        ∃! x : ℝ × ℝ × ℝ, IsHopfieldRSSolution α β β h m x.1 x.2.1 x.2.2) ∧
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {μ q r : ℝ}, IsHopfieldRSSolution (Fintype.card κ / Fintype.card ι) β β h m μ q r →
      |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] - μ| ≤ K / Fintype.card ι ∧
      |hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] - q| ≤ K / Fintype.card ι ∧
      |hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] -
          Fintype.card κ / Fintype.card ι * (1 - β * (1 - q) ^ 2) / (1 - β * (1 - q)) ^ 2| ≤
        K / Fintype.card ι ∧
      |hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] - r| ≤ K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ := exists_const_abs_scaled_overlap_sub_replicaSymmetric_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨hex, K, hK, H⟩ := H hβ hh hm hroot
  refine ⟨fun α hα hα' => hex α hα hα' β ⟨by linarith, le_rfl⟩, K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hload μ q r hS
  have h1 := H k₀ hζ hN hload zero_le_one le_rfl (b := β) (by ring) hS
  simp only [Submodule.orthogonalScaling_one, ContinuousLinearMap.id_apply] at h1
  simpa only [tilted_neg_hopfieldHamiltonian_eq_rowGibbs _ _ _ hN] using h1

/-- If the pairs `(μ, β √r)` of solutions converge, then so do the solutions. -/
private theorem tendsto_solution_of_tendsto_pair {β h m μ q r : ℝ} (hβ : 0 < β) {I : Type*}
    {l : Filter I} {a : I → ℝ} {α : ℝ} {x : I → ℝ × ℝ × ℝ} (hα : 0 ≤ α)
    (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hx : ∀ᶠ i in l, IsHopfieldRSSolution (a i) β β h m (x i).1 (x i).2.1 (x i).2.2)
    (hS : IsHopfieldRSSolution α β β h m μ q r)
    (hlim : Tendsto (fun i => ((x i).1, β * √(x i).2.2)) l (𝓝 (μ, β * √r))) :
    Tendsto (fun i => (x i).1) l (𝓝 μ) ∧ Tendsto (fun i => (x i).2.1) l (𝓝 q) ∧
      Tendsto (fun i => (x i).2.2) l (𝓝 r) := by
  have h2 : Tendsto (fun i => β * √(x i).2.2) l (𝓝 (β * √r)) := hlim.snd_nhds
  refine ⟨hlim.fst_nhds, ?_, ?_⟩
  · have hbd : ∀ᶠ i in l, β * √(x i).2.2 ≤ β * √r + 1 :=
      (h2.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ => le_of_lt
    have h0 := (tendsto_iff_dist_tendsto_zero.1 hlim).const_mul (2 * β + 2 * (β * √r + 1))
    rw [mul_zero] at h0
    refine tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0)
    filter_upwards [hx, hbd] with i hi hb
    have := abs_integral_tanh_sq_sub_le_mul_dist (h := h) hβ.le (p := (μ, β * √r))
      (p' := ((x i).1, β * √(x i).2.2)) (τ := β * √r + 1) ⟨by positivity, by linarith⟩
      ⟨by positivity, hb⟩
    simpa only [hS.overlap_eq, hi.overlap_eq, ← Real.dist_eq] using this
  · have h3 := ((h2.div_const β).pow 2)
    have hr0 := hS.variance_nonneg hα
    simp only [mul_div_cancel_left₀ _ hβ.ne', Real.sq_sqrt hr0] at h3
    refine h3.congr' ?_
    filter_upwards [hx, ha] with i hi hai
    exact Real.sq_sqrt (hi.variance_nonneg hai)

/-- **The limits of the overlaps of the Hopfield model.** For `β > 1`, `h > 0`, the positive root
`m = tanh (β m + h)` and a load `0 ≤ α < m⁴ / (L β)`, consider any family of systems with
`N = card ι → ∞` and `M / N → α`. Then the magnetization `ν(m_{k₀})`, the overlap `ν(R_{1,2})`
and the noise overlap `ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²))` converge to the solution `(μ, q, r)` of the
replica-symmetric equations at load `α`. -/
theorem exists_const_tendsto_overlap_replicaSymmetric :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∀ {α : ℝ}, 0 ≤ α → α < m ^ 4 / (L * β) → ∀ {μ q r : ℝ}, IsHopfieldRSSolution α β β h m μ q r →
      ∀ {I : Type*} {l : Filter I} {Ω : I → Type w} {ι : I → Type u} {κ : I → Type v}
      [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
      [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (k₀ : ∀ i, κ i)
      {ζ : ∀ i, ι i × κ i → Ω i → ℤˣ}, (∀ i, IsPivotSignArray (k₀ i) (ζ i) (P i)) →
      Tendsto (fun i => (Fintype.card (ι i) : ℝ)) l atTop →
      Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α) →
      Tendsto (fun i => hopfieldMeanMagnetization[P i, β, fun _ => h, ζ i; k₀ i]) l (𝓝 μ) ∧
      Tendsto (fun i => hopfieldMeanOverlap[P i, β, fun _ => h, ζ i;
        (Fintype.card (ι i) : ℝ)]) l (𝓝 q) ∧
      Tendsto (fun i => hopfieldMeanNoiseOverlap[P i, β, fun _ => h, ζ i; k₀ i]) l (𝓝 r) := by
  obtain ⟨L, hL, H⟩ := exists_const_abs_overlap_sub_replicaSymmetric_le.{u, v, w}
  obtain ⟨Λ, hΛ, τ, -, H₃⟩ := exists_const_hopfieldRSMap_contraction
  refine ⟨L + Λ, by linarith, fun {β h m} hβ hh hm hroot {α} hα hαlt {μ q r} hS => ?_⟩
  intro I l Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hload
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  obtain ⟨hex, K, hK, H⟩ := H hβ hh hm hroot
  obtain ⟨-, -, hC⟩ := H₃ β h m hβ hh.le hm hroot
  have hLle : m ^ 4 / ((L + Λ) * β) ≤ m ^ 4 / (L * β) := by
    gcongr
    linarith
  have hadm {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ m ^ 4 / ((L + Λ) * β)) :
      IsHopfieldRSContraction a β β h m (τ β m) :=
    hC a h0 (hopfield_load_admissible_of_le_div hΛ (by linarith) hβ hm hm1 ha).2 β ⟨hβ0.le, le_rfl⟩
  set a : I → ℝ := fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) with haeq
  have ha0 (i : I) : 0 ≤ a i := by positivity
  have hle : ∀ᶠ i in l, a i ≤ m ^ 4 / ((L + Λ) * β) :=
    (hload.eventually (gt_mem_nhds hαlt)).mono fun _ => le_of_lt
  have hchoice (i : I) : ∃ x : ℝ × ℝ × ℝ, a i ≤ m ^ 4 / ((L + Λ) * β) →
      IsHopfieldRSSolution (a i) β β h m x.1 x.2.1 x.2.2 := by
    by_cases hi : a i ≤ m ^ 4 / ((L + Λ) * β)
    · obtain ⟨x, hx, -⟩ := hex (a i) (ha0 i) (hi.trans hLle)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hchoice
  have hx' := hle.mono hx
  obtain ⟨t1, t2, t3⟩ := tendsto_solution_of_tendsto_pair hβ0 hα (Eventually.of_forall ha0) hx' hS
    ((hadm hα hαlt.le).tendsto_of_tendsto_load hm hload
      (hle.mono fun i hi => hadm (ha0 i) hi) hx' hS)
  have hzero : Tendsto (fun i => K / Fintype.card (ι i)) l (𝓝 0) :=
    hN.const_div_atTop K
  have hfin {f : I → ℝ} {g : I → ℝ} {c : ℝ} (hg : Tendsto g l (𝓝 c))
      (hfg : ∀ᶠ i in l, |f i - g i| ≤ K / Fintype.card (ι i)) :
      Tendsto f l (𝓝 c) := by
    have h1 := (squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hfg) hzero).add hg
    simpa using h1
  have hall : ∀ᶠ i in l, _ := (hle.and (hN.eventually_gt_atTop 0)).mono fun i hi =>
    H (k₀ i) (hζ i) (Nat.cast_pos.1 hi.2)
      ((div_le_iff₀ hi.2).1 (hi.1.trans hLle)) (hx i hi.1)
  exact ⟨hfin t1 (hall.mono fun i hi => hi.1), hfin t2 (hall.mono fun i hi => hi.2.1),
    hfin t3 (hall.mono fun i hi => hi.2.2.2)⟩

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.UniformBoundOnCompact
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapMomentBound
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FieldReversal

/-!
# Uniform replica symmetry up to the de Almeida–Thouless line

A compact set of solutions `(β, h, q)` of the fixed point equation with `h ≠ 0`, all strictly below
the de Almeida–Thouless line, is uniformly replica symmetric. Hence the results of Talagrand's
Section 1.10, in particular the central limit theorem for the overlaps, hold up to this line.

## Main results

* `SpinGlasses.isUniformlyReplicaSymmetric_of_isCompact`: the statement above.
* `SpinGlasses.isUniformlyReplicaSymmetric_singleton`: the case of one point.

## References

* S. Kusuoka and S. Nakajima, arXiv:2608.23413, Theorem 1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- The even moments of the overlap are bounded near a point strictly below the de
Almeida–Thouless line, for a nonzero field of any sign. -/
theorem exists_eventually_integral_sk_overlap_pow_le {β h q : ℝ}
    (hh : h ≠ 0) (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) (k : ℕ) :
    ∃ K ≥ 0, ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q),
      ∫ z, Real.tanh (x.1 * √x.2.2 * z + x.2.1) ^ 2 ∂gaussianReal 0 1 = x.2.2 → ∀ N : ℕ,
        ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x.2.2) ^ (2 * k)
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (fun a : Fin (N + 1) → ℤˣ =>
              (Real.sqrt (N + 1))⁻¹ * x.1 *
                (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              x.2.1 * ∑ i, (a i : ℝ)))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ K / (N + 1) ^ k := by
  rcases hh.lt_or_gt with hneg | hpos
  · have hfix' : ∫ z, Real.tanh (β * √q * z + -h) ^ 2 ∂gaussianReal 0 1 = q := by
      rw [integral_tanh_pow_neg_field _ _ even_two, hfix]
    have hAT' : β ^ 2 *
        ∫ z, (1 - Real.tanh (β * √q * z + -h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1 := by
      rw [integral_one_sub_tanh_sq_sq_eq] at hAT ⊢
      rwa [integral_tanh_pow_neg_field _ _ even_two,
        integral_tanh_pow_neg_field _ _ (by decide : Even 4)]
    obtain ⟨K, hK, hev⟩ := exists_eventually_sk_overlap_even_moment_le_of_almeidaThouless_lt_one
      (neg_pos.2 hneg) hfix' hAT' k
    have hcont : Tendsto (fun x : ℝ × ℝ × ℝ => (x.1, -x.2.1, x.2.2)) (𝓝 (β, h, q))
        (𝓝 (β, -h, q)) := (by fun_prop : Continuous _).tendsto (β, h, q)
    refine ⟨K, hK, (hcont.eventually hev).mono fun x hx hfx N => ?_⟩
    have h1 := hx (by rwa [integral_tanh_pow_neg_field _ _ even_two]) N _ fun Φ => rfl
    rw [integral_integral_sk_replica_neg_field] at h1
    simpa [dotProduct] using h1
  · obtain ⟨K, hK, hev⟩ :=
      exists_eventually_sk_overlap_even_moment_le_of_almeidaThouless_lt_one hpos hfix hAT k
    exact ⟨K, hK, hev.mono fun x hx hfx N => hx hfx N _ fun Φ => rfl⟩

/-- **Uniform replica symmetry on compact sets below the de Almeida–Thouless line.** A compact set
of solutions of the fixed point equation with nonzero field that satisfy the strict de
Almeida–Thouless condition is uniformly replica symmetric. -/
theorem isUniformlyReplicaSymmetric_of_isCompact {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsCompact Θ)
    (hh : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ → h ≠ 0)
    (hfix : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ →
      ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ →
      β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    IsUniformlyReplicaSymmetric Θ where
  fixedPoint := hfix
  exists_sq_le := by
    obtain ⟨B, hB⟩ := hΘ.bddAbove_image (f := fun x : ℝ × ℝ × ℝ => x.1 ^ 2) (by fun_prop)
    exact ⟨B, fun hx => hB ⟨_, hx, rfl⟩⟩
  exists_almeidaThouless_le := by
    obtain ⟨M, hM⟩ := hΘ.exists_forall_mem_of_eventually_of_monotone (α := ℝ)
      (p := fun M x => 0 < M ∧ x.1 ^ 2 *
        ∫ z, (1 - Real.tanh (x.1 * √x.2.2 * z + x.2.1) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1 - M⁻¹)
      (fun x _ M M' hMM ⟨h0, hx⟩ => ⟨h0.trans_le hMM,
        hx.trans (sub_le_sub_left (inv_anti₀ h0 hMM) 1)⟩) fun ⟨β, h, q⟩ hx => by
          obtain ⟨δ, hδ, hev⟩ := exists_pos_eventually_almeidaThouless_le (hAT hx)
          exact ⟨δ⁻¹, (hev.filter_mono nhdsWithin_le_nhds).mono fun y hy =>
            ⟨inv_pos.2 hδ, by rwa [inv_inv]⟩⟩
    exact ⟨(max M 1)⁻¹, by positivity, fun {β h q} hx => (hM _ hx).2.trans
      (sub_le_sub_left (inv_anti₀ (hM _ hx).1 (le_max_left M 1)) 1)⟩
  exists_moment_le r := by
    obtain ⟨K, hK⟩ := hΘ.exists_forall_mem_of_eventually_of_monotone (α := ℝ)
      (p := fun K x => ∀ N : ℕ,
        ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x.2.2) ^ (2 * r)
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (fun a : Fin (N + 1) → ℤˣ =>
              (Real.sqrt (N + 1))⁻¹ * x.1 *
                (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              x.2.1 * ∑ i, (a i : ℝ)))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ K / (N + 1) ^ r)
      (fun x _ K K' hKK hx N => (hx N).trans (by gcongr)) fun ⟨β, h, q⟩ hx => by
        obtain ⟨K, -, hev⟩ :=
          exists_eventually_integral_sk_overlap_pow_le (hh hx) (hfix hx) (hAT hx) r
        exact ⟨K, eventually_nhdsWithin_iff.2 (hev.mono fun ⟨β', h', q'⟩ hy hyΘ =>
          hy (hfix hyΘ))⟩
    exact ⟨max K 1, by positivity, fun β h q hx N => (hK _ hx N).trans (by
      gcongr
      exact le_max_left K 1)⟩

/-- A single solution of the fixed point equation with nonzero field, strictly below the de
Almeida–Thouless line, is a uniformly replica symmetric set. -/
theorem isUniformlyReplicaSymmetric_singleton {β h q : ℝ} (hh : h ≠ 0)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    IsUniformlyReplicaSymmetric {(β, h, q)} := by
  refine isUniformlyReplicaSymmetric_of_isCompact isCompact_singleton ?_ ?_ ?_ <;>
  · intro β' h' q' hx
    obtain ⟨rfl, rfl, rfl⟩ := by simpa using hx
    assumption

end SpinGlasses

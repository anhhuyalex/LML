/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.PowDerivative
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ReplicaSymmetricFreeEnergy

/-!
# Moments of the centered free energy along the `s`-interpolation

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, preparation of
Eqs. (2.107)--(2.109). Let `A(s, ω)` be the free energy per spin of the `s`-interpolating
Hamiltonian with `N + 1` spins and `M` constraints.

## Main statements

* `memLp_interp_log_partition_and_deriv`: `A(s, ω) - a` and the bound of its derivative in `s` have
  moments of all orders in the disorder;
* `integrable_mul_interp_log_partition_pow`: `X(ω) (A(s, ω) - a)^m` is integrable in the disorder
  when `X` is square integrable;
* `hasDerivAt_interpolating_fixed_center_pow_raw`: the derivative of `s ↦ 𝔼 (A(s, ω) - a)^m` for a
  fixed center `a`, before integration by parts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-! ### Shifted powers of the free energy -/

/-- The derivative of the shifted power `t ↦ (L⁻¹ * t - a) ^ m`. -/
theorem hasDerivAt_inv_mul_sub_pow (L a : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (L⁻¹ * t - a) ^ m) (m * L⁻¹ * (L⁻¹ * t - a) ^ (m - 1)) t :=
  ((((hasDerivAt_id t).const_mul L⁻¹).sub_const a).pow m).congr_deriv (by simp; ring)

/-! ### Moments and the derivative of the centered power -/

/-- The absolute value of one external Gaussian of the disorder has moments of all orders. -/
theorem memLp_abs_snd_interpDisorder (N M : ℕ) (i : Fin (N + 1)) (p : ℝ≥0) :
    MemLp (fun ω : InterpDisorder N M => |ω.2 i|) p (interpDisorderLaw N M) :=
  ((memLp_coord_pi_gaussianReal i p).comp_snd _).norm

/-- The centered free energy per spin has moments of all orders, and so do its upper bound (the same
for all `s`) and the upper bound of its derivative in `s` on `[δ, 1 - δ]`. -/
theorem memLp_interp_log_partition_and_deriv
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q r a δ : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (p : ℝ≥0) :
    let P := (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let b_ω (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      |D₁| * (1 / (2 * Real.sqrt δ)) *
        (∑ k : Fin M, ((Real.sqrt (N + 1 : ℕ))⁻¹ * (∑ i : Fin (N + 1), |ω.1.1 k i|) +
          Real.sqrt q * |ω.1.2 k|)) +
        (1 / (2 * Real.sqrt δ)) * ∑ i : Fin (N + 1), |ω.2 i| * Real.sqrt r
    let dom_A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ *
        (((N : ℝ) + 1) * Real.log 2 + M * B + ∑ i : Fin (N + 1), |ω.2 i| * Real.sqrt r) + |a|
    MemLp b_ω p P ∧ MemLp dom_A p P ∧
      MemLp (fun ω => ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s) - a) p P := by
  intro P μ_s E_s b_ω dom_A
  have hsum_z' : MemLp (fun ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) =>
      ∑ i : Fin (N + 1), |ω.2 i| * Real.sqrt r) p P :=
    memLp_finsetSum Finset.univ fun i _ =>
      (memLp_abs_snd_interpDisorder N M i p).mul_const (Real.sqrt r)
  have hbω_mem : MemLp b_ω p P := by
    have h1 : MemLp (fun ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) =>
        ∑ k : Fin M, ((Real.sqrt (N + 1 : ℕ))⁻¹ * (∑ i : Fin (N + 1), |ω.1.1 k i|) +
          Real.sqrt q * |ω.1.2 k|)) p P :=
      memLp_finsetSum Finset.univ fun k _ =>
        ((memLp_finsetSum Finset.univ fun i _ =>
          (memLp_interpQuenchedCoord N M k (.inl i) p).norm).const_mul _).add
        ((memLp_interpQuenchedCoord N M k (.inr ()) p).norm.const_mul _)
    exact (h1.const_mul _).add (hsum_z'.const_mul _)
  have hdomA_mem : MemLp dom_A p P :=
    (((memLp_const (((N : ℝ) + 1) * Real.log 2 + M * B)).add hsum_z').const_mul _).add
      (memLp_const |a|)
  obtain ⟨hm_log, hbd_log⟩ := measurable_and_abs_log_interpPartition_le (N := N) (M := M)
    hu hB q r hs0
  have hA_mem : MemLp
      (fun ω => ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s) - a) p P := by
    refine MemLp.mono' hdomA_mem
      (((hm_log.const_mul _).sub_const a).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (N : ℝ) + 1))]
    exact mul_le_mul_of_nonneg_left (hbd_log ω) (by positivity)
  exact ⟨hbω_mem, hdomA_mem, hA_mem⟩

/-- The product of a square integrable function of the disorder and a power of the centered free
energy per spin is integrable. -/
theorem integrable_mul_interp_log_partition_pow {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, |u x| ≤ B) (q r a : ℝ) {s : ℝ} (hs0 : 0 ≤ s) {X : InterpDisorder N M → ℝ}
    (hX : MemLp X 2 (interpDisorderLaw N M)) (m : ℕ) :
    Integrable (fun ω => X ω * (((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp
        (interpEnergy N M (fun S => ∑ k, u (S k)) q r s ω x) ∂interpBase N M) - a) ^ m)
      (interpDisorderLaw N M) :=
  hX.integrable_mul_pow m
    (memLp_interp_log_partition_and_deriv (N := N) (M := M) hu hB (D₁ := 0) q r a 1 hs0
      ((2 * m : ℕ) : ℝ≥0)).2.2

/-- Raw differentiation of `s' ↦ 𝔼[(A(s') - a)^m]` on `s ∈ (0, 1)` for a fixed center `a`. -/
theorem hasDerivAt_interpolating_fixed_center_pow_raw
    {N M : ℕ} {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (q r a : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k : Fin M) : ℝ :=
      Real.sqrt s' * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s') * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k)
    let S'_fn (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k : Fin M) : ℝ :=
      (1 / (2 * Real.sqrt s')) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s'))) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k)
    let E_s (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (S_fn s' ω x k)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s') * ω.2 i * Real.sqrt r
    let A (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s s' ω x) ∂μ_s)
    HasDerivAt (fun s' => ∫ ω, (A s' ω - a) ^ m ∂P)
      ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * ∫ ω,
        (∫ x, ((∑ k : Fin M, S'_fn s ω x k * deriv u (S_fn s ω x k)) -
          (1 / (2 * Real.sqrt (1 - s))) *
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
          ∂(μ_s.tilted (E_s s ω))) * (A s ω - a) ^ (m - 1) ∂P) s := by
  intro P_g P_z P_z' P μ_s S_fn S'_fn E_s A
  obtain ⟨δ, hδ, hδ_bd⟩ := exists_Ioo_nhds_bound hs
  obtain ⟨hF'_m, hpt_δ⟩ := hasDerivAt_and_abs_le_log_interpPartition (N := N) (M := M)
    hu hB hD₁ q r hδ
  obtain ⟨hb, -, -⟩ := memLp_interp_log_partition_and_deriv (N := N) (M := M)
    hu.continuous.measurable hB (D₁ := D₁) q r a δ hs.1.le 2
  obtain ⟨-, hdom, -⟩ := memLp_interp_log_partition_and_deriv (N := N) (M := M)
    hu.continuous.measurable hB (D₁ := D₁) q r a δ hs.1.le ((2 * m : ℕ) : ℝ≥0)
  have hlog (t : ℝ) (ht : 0 ≤ t) := measurable_and_abs_log_interpPartition_le (N := N) (M := M)
    hu.continuous.measurable hB q r ht
  have ht0 (t : ℝ) (ht : t ∈ Ioo (s - δ) (s + δ)) : 0 ≤ t := hδ.le.trans (hδ_bd t ht).1
  have hN : |((N : ℝ) + 1)⁻¹| = ((N : ℝ) + 1)⁻¹ := abs_of_nonneg (by positivity)
  have h := hasDerivAt_integral_pow_of_dominated (P := P) (m := m) (f := fun t ω => A t ω - a)
    (f' := fun t ω => ((N : ℝ) + 1)⁻¹ * ∫ x,
      ((∑ k : Fin M, S'_fn t ω x k * deriv u (S_fn t ω x k)) -
        (1 / (2 * Real.sqrt (1 - t))) * ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
        ∂(μ_s.tilted (E_s t ω)))
    (Ioo_mem_nhds (by linarith) (by linarith : s < s + δ))
    (fun t ht => (((hlog t (ht0 t ht)).1.const_mul _).sub_const a).aestronglyMeasurable)
    ((hF'_m s).const_mul _).aestronglyMeasurable
    ((hb.add (memLp_const _)).const_mul ((N : ℝ) + 1)⁻¹) hdom
    (ae_of_all _ fun ω t ht => (abs_sub _ _).trans (add_le_add (by
      rw [abs_mul, hN]
      exact mul_le_mul_of_nonneg_left ((hlog t (ht0 t ht)).2 ω) (by positivity)) le_rfl))
    (ae_of_all _ fun ω t ht => by
      rw [abs_mul, hN]
      exact mul_le_mul_of_nonneg_left (hpt_δ ω (hδ_bd t ht).1 (hδ_bd t ht).2).2 (by positivity))
    (ae_of_all _ fun ω t ht =>
      ((hpt_δ ω (hδ_bd t ht).1 (hδ_bd t ht).2).1.const_mul _).sub_const a)
  simpa only [mul_assoc, integral_const_mul] using h

end SpinGlasses

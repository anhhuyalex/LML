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

/-- The free energy per spin `A(s, ω) = (N + 1)⁻¹ log ∫ exp E_s` of the interpolating system. -/
local notation "A[" N ", " M ", " u ", " q ", " r "](" s ", " ω ")" => ((N : ℝ) + 1)⁻¹ *
  Real.log (∫ x, Real.exp (interpEnergy N M (fun S => ∑ k, u (S k)) q r s ω x) ∂interpBase N M)

/-- The centered free energy per spin has moments of all orders, and so do its upper bound (the same
for all `s`) and the upper bound of its derivative in `s` on `[δ, 1 - δ]`. -/
theorem memLp_interp_log_partition_and_deriv
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q r a δ : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (p : ℝ≥0) :
    MemLp (interpDerivDisorderBound N M D₁ δ q r) p (interpDisorderLaw N M) ∧
      MemLp (fun ω => ((N : ℝ) + 1)⁻¹ * (((N : ℝ) + 1) * Real.log 2 + M * B +
        ∑ i, |ω.2 i| * √r) + |a|) p (interpDisorderLaw N M) ∧
      MemLp (fun ω => A[N, M, u, q, r](s, ω) - a) p (interpDisorderLaw N M) := by
  have hsum : MemLp (fun ω : InterpDisorder N M => ∑ i, |ω.2 i| * √r) p (interpDisorderLaw N M) :=
    memLp_finsetSum Finset.univ fun i _ =>
      (memLp_abs_snd_interpDisorder N M i p).mul_const √r
  have hquenched : MemLp (fun ω : InterpDisorder N M =>
      ∑ k : Fin M, ((√(N + 1 : ℕ))⁻¹ * (∑ i, |ω.1.1 k i|) + √q * |ω.1.2 k|)) p
      (interpDisorderLaw N M) :=
    memLp_finsetSum Finset.univ fun k _ =>
      ((memLp_finsetSum Finset.univ fun i _ =>
        (memLp_interpQuenchedCoord N M k (.inl i) p).norm).const_mul _).add
      ((memLp_interpQuenchedCoord N M k (.inr ()) p).norm.const_mul _)
  have hdom : MemLp (fun ω : InterpDisorder N M => ((N : ℝ) + 1)⁻¹ * (((N : ℝ) + 1) * Real.log 2 +
      M * B + ∑ i, |ω.2 i| * √r) + |a|) p (interpDisorderLaw N M) :=
    (((memLp_const (((N : ℝ) + 1) * Real.log 2 + M * B)).add hsum).const_mul _).add
      (memLp_const |a|)
  obtain ⟨hm_log, hbd_log⟩ := measurable_and_abs_log_interpPartition_le (N := N) (M := M)
    hu hB q r hs0
  refine ⟨(hquenched.const_mul _).add (hsum.const_mul _), hdom, hdom.mono'
    ((hm_log.const_mul _).sub_const a).aestronglyMeasurable (ae_of_all _ fun ω => ?_)⟩
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (N : ℝ) + 1))]
  exact mul_le_mul_of_nonneg_left (hbd_log ω) (by positivity)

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
    HasDerivAt (fun s' => ∫ ω, (A[N, M, u, q, r](s', ω) - a) ^ m ∂interpDisorderLaw N M)
      ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * ∫ ω,
        (∫ x, interpEnergyDeriv N M (fun k S => deriv u (S k)) q r s ω x
          ∂((interpBase N M).tilted (interpEnergy N M (fun S => ∑ k, u (S k)) q r s ω))) *
          (A[N, M, u, q, r](s, ω) - a) ^ (m - 1) ∂interpDisorderLaw N M) s := by
  obtain ⟨δ, hδ, hδ_bd⟩ := exists_Ioo_nhds_bound hs
  have hV := hasFDerivAt_sum_comp_apply (M := M) hu
  have hVm : Measurable fun S : Fin M → ℝ => ∑ k, u (S k) :=
    Finset.measurable_sum _ fun k _ => hu.continuous.measurable.comp (measurable_pi_apply k)
  have hV'm (k : Fin M) : Measurable fun S : Fin M → ℝ => deriv u (S k) :=
    (measurable_deriv u).comp (measurable_pi_apply k)
  have hVb := abs_sum_comp_apply_le (M := M) hB
  have hV'b (k : Fin M) (S : Fin M → ℝ) : |deriv u (S k)| ≤ D₁ := hD₁ (S k)
  obtain ⟨hb, -, -⟩ := memLp_interp_log_partition_and_deriv (N := N) (M := M)
    hu.continuous.measurable hB (D₁ := D₁) q r a δ hs.1.le 2
  obtain ⟨-, hdom, -⟩ := memLp_interp_log_partition_and_deriv (N := N) (M := M)
    hu.continuous.measurable hB (D₁ := D₁) q r a δ hs.1.le ((2 * m : ℕ) : ℝ≥0)
  have hlog (t : ℝ) (ht : 0 ≤ t) := measurable_and_abs_log_interpPartition_le (N := N) (M := M)
    hu.continuous.measurable hB q r ht
  have ht0 (t : ℝ) (ht : t ∈ Ioo (s - δ) (s + δ)) : 0 ≤ t := hδ.le.trans (hδ_bd t ht).1
  have hN : |((N : ℝ) + 1)⁻¹| = ((N : ℝ) + 1)⁻¹ := abs_of_nonneg (by positivity)
  have h := hasDerivAt_integral_pow_of_dominated (P := interpDisorderLaw N M) (m := m)
    (f := fun t ω => A[N, M, u, q, r](t, ω) - a)
    (f' := fun t ω => ((N : ℝ) + 1)⁻¹ * ∫ x,
      interpEnergyDeriv N M (fun k S => deriv u (S k)) q r t ω x
      ∂((interpBase N M).tilted (interpEnergy N M (fun S => ∑ k, u (S k)) q r t ω)))
    (Ioo_mem_nhds (by linarith) (by linarith : s < s + δ))
    (fun t ht => (((hlog t (ht0 t ht)).1.const_mul _).sub_const a).aestronglyMeasurable)
    ((measurable_integral_tilted_dep (measurable_interpEnergy_uncurry N M hVm q r s)
      (measurable_interpEnergyDeriv_uncurry N M hV'm q r s)).const_mul _).aestronglyMeasurable
    ((hb.add (memLp_const _)).const_mul ((N : ℝ) + 1)⁻¹) hdom
    (ae_of_all _ fun ω t ht => (abs_sub _ _).trans (add_le_add (by
      rw [abs_mul, hN]
      exact mul_le_mul_of_nonneg_left ((hlog t (ht0 t ht)).2 ω) (by positivity)) le_rfl))
    (ae_of_all _ fun ω t ht => by
      rw [abs_mul, hN]
      exact mul_le_mul_of_nonneg_left
        (abs_integral_interpEnergyDeriv_tilted_le N M hVm hV'm hVb hV'b
        q r hδ (hδ_bd t ht).1 (hδ_bd t ht).2 ω) (by positivity))
    (ae_of_all _ fun ω t ht =>
      ((hasDerivAt_log_integral_exp_interpEnergy N M hV hVb hV'b q r
        ⟨hδ.trans_le (hδ_bd t ht).1, by linarith [(hδ_bd t ht).2]⟩ ω).const_mul _).sub_const a)
  simpa only [mul_assoc, integral_const_mul] using h

end SpinGlasses

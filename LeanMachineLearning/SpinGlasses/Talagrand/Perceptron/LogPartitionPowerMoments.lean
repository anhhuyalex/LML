/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MomentHolder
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
* `hasDerivAt_interpolating_fixed_center_pow_raw`: the derivative of `s ↦ 𝔼 (A(s, ω) - a)^m` for a
  fixed center `a`, before integration by parts;
* `memLp_two_interp_field_deriv_gibbs`: the Gibbs average of the derivative of one constraint field
  is square integrable in the disorder.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-! ### Shifted powers of the free energy -/

/-- For `A₀, a : ℝ`, `L > 0`, and `m : ℕ`, the shifted power `t ↦ (A₀ + L⁻¹ * t - a) ^ m` is
differentiable with derivative `m * L⁻¹ * (A₀ + L⁻¹ * t - a) ^ (m - 1)` and satisfies uniform bounds
on every symmetric interval `[-B, B]` (`B ≥ 0`). -/
theorem differentiable_and_abs_le_shift_pow_on_Icc
    (A₀ a L : ℝ) (hL : 0 < L) (m : ℕ) :
    let G (t : ℝ) : ℝ := (A₀ + L⁻¹ * t - a) ^ m
    Differentiable ℝ G ∧
      (∀ t, HasDerivAt G ((m : ℝ) * L⁻¹ * (A₀ + L⁻¹ * t - a) ^ (m - 1)) t) ∧
      (∀ {B : ℝ}, 0 ≤ B → ∀ t ∈ Icc (-B) B, |G t| ≤ (|A₀ - a| + L⁻¹ * B) ^ m) ∧
      (∀ {B : ℝ}, 0 ≤ B → ∀ t ∈ Icc (-B) B,
        |deriv G t| ≤ (m : ℝ) * L⁻¹ * (|A₀ - a| + L⁻¹ * B) ^ (m - 1)) := by
  intro G
  have hhd : ∀ t : ℝ, HasDerivAt G ((m : ℝ) * L⁻¹ * (A₀ + L⁻¹ * t - a) ^ (m - 1)) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ => A₀ + L⁻¹ * x - a) L⁻¹ t := by
      simpa using (((hasDerivAt_id t).const_mul L⁻¹).const_add A₀).sub_const a
    exact ((hasDerivAt_pow m (A₀ + L⁻¹ * t - a)).comp t hlin).congr_deriv (by ring)
  have htri : ∀ {B t : ℝ}, t ∈ Icc (-B) B → |A₀ + L⁻¹ * t - a| ≤ |A₀ - a| + L⁻¹ * B := by
    intro B t ht
    have heq : A₀ + L⁻¹ * t - a = (A₀ - a) + L⁻¹ * t := by ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos (inv_pos.2 hL)]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ht) (inv_nonneg.2 hL.le)
  refine ⟨fun t => (hhd t).differentiableAt, hhd, ?_, ?_⟩
  · intro B _ t ht
    dsimp only [G]
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (htri ht) m
  · intro B _ t ht
    rw [(hhd t).deriv, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
      abs_of_pos (inv_pos.2 hL), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (htri ht) (m - 1))
      (by positivity)

/-- The shifted power `t ↦ (A₀ + L⁻¹ * t - a) ^ m` is differentiable, and it and its derivative are
at most a constant times `exp |t|` on the whole line. -/
theorem differentiable_and_exp_le_shift_pow
    (A₀ a L : ℝ) (hL : 0 < L) (m : ℕ) :
    let G (t : ℝ) : ℝ := (A₀ + L⁻¹ * t - a) ^ m
    Differentiable ℝ G ∧
      (∀ t, HasDerivAt G ((m : ℝ) * L⁻¹ * (A₀ + L⁻¹ * t - a) ^ (m - 1)) t) ∧
      (∀ t, |G t| ≤ (2 ^ m * (|A₀ - a| ^ m + (L⁻¹) ^ m * (Nat.factorial m : ℝ))) *
        Real.exp |t|) ∧
      (∀ t, |deriv G t| ≤ ((m : ℝ) * L⁻¹ *
          (2 ^ (m - 1) * (|A₀ - a| ^ (m - 1) + (L⁻¹) ^ (m - 1) * (Nat.factorial (m - 1) : ℝ)))) *
        Real.exp |t|) := by
  intro G
  have hhd : ∀ t : ℝ, HasDerivAt G ((m : ℝ) * L⁻¹ * (A₀ + L⁻¹ * t - a) ^ (m - 1)) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ => A₀ + L⁻¹ * x - a) L⁻¹ t := by
      simpa using (((hasDerivAt_id t).const_mul L⁻¹).const_add A₀).sub_const a
    exact ((hasDerivAt_pow m (A₀ + L⁻¹ * t - a)).comp t hlin).congr_deriv (by ring)
  have hpow_exp : ∀ (p : ℕ) (t : ℝ), |A₀ + L⁻¹ * t - a| ^ p ≤
      (2 ^ p * (|A₀ - a| ^ p + (L⁻¹) ^ p * (Nat.factorial p : ℝ))) * Real.exp |t| := by
    intro p t
    have htri : |A₀ + L⁻¹ * t - a| ≤ |A₀ - a| + L⁻¹ * |t| := by
      rw [show A₀ + L⁻¹ * t - a = (A₀ - a) + L⁻¹ * t by ring]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul, abs_of_pos (inv_pos.2 hL)]))
    have h1 : |A₀ + L⁻¹ * t - a| ^ p ≤ 2 ^ p * (|A₀ - a| ^ p + (L⁻¹) ^ p * |t| ^ p) := by
      calc |A₀ + L⁻¹ * t - a| ^ p
          ≤ (|A₀ - a| + L⁻¹ * |t|) ^ p := pow_le_pow_left₀ (abs_nonneg _) htri p
        _ ≤ 2 ^ (p - 1) * (|A₀ - a| ^ p + (L⁻¹ * |t|) ^ p) :=
            add_pow_le (abs_nonneg _) (by positivity) p
        _ ≤ 2 ^ p * (|A₀ - a| ^ p + (L⁻¹ * |t|) ^ p) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ one_le_two (Nat.sub_le p 1)) (by positivity)
        _ = 2 ^ p * (|A₀ - a| ^ p + (L⁻¹) ^ p * |t| ^ p) := by rw [mul_pow]
    calc |A₀ + L⁻¹ * t - a| ^ p
        ≤ 2 ^ p * (|A₀ - a| ^ p * 1 + (L⁻¹) ^ p * |t| ^ p) := by linarith
      _ ≤ 2 ^ p * (|A₀ - a| ^ p * Real.exp |t| +
            (L⁻¹) ^ p * ((Nat.factorial p : ℝ) * Real.exp |t|)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (Real.one_le_exp (abs_nonneg t)) (by positivity))
            (mul_le_mul_of_nonneg_left (Real.pow_le_factorial_mul_exp (abs_nonneg t) p)
              (by positivity))) (by positivity)
      _ = (2 ^ p * (|A₀ - a| ^ p + (L⁻¹) ^ p * (Nat.factorial p : ℝ))) * Real.exp |t| := by ring
  refine ⟨fun t => (hhd t).differentiableAt, hhd,
    fun t => by dsimp only [G]; rw [abs_pow]; exact hpow_exp m t, fun t => ?_⟩
  rw [(hhd t).deriv, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
    abs_of_pos (inv_pos.2 hL), abs_pow]
  exact (mul_le_mul_of_nonneg_left (hpow_exp (m - 1) t) (by positivity)).trans_eq (by ring)

/-! ### Moments and the derivative of the centered power -/

/-- The absolute value of one external Gaussian of the disorder has moments of all orders. -/
theorem memLp_abs_snd_interpDisorder (N M : ℕ) (i : Fin (N + 1)) (p : ℝ≥0) :
    MemLp (fun ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) => |ω.2 i|) p
      (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) :=
  (memLp_coord_pi_gaussianReal i p).norm.comp_measurePreserving
    (measurePreserving_snd
      (μ := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (ν := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))

private lemma memLp_abs_fst_snd_interpDisorder (N M : ℕ) (k : Fin M) (p : ℝ≥0) :
    MemLp (fun ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) => |ω.1.2 k|) p
      (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) :=
  ((memLp_coord_pi_gaussianReal k p).norm.comp_measurePreserving
    (measurePreserving_snd
      (μ := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1))).comp_measurePreserving
    (measurePreserving_fst
      (μ := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (ν := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))

private lemma memLp_abs_fst_fst_interpDisorder (N M : ℕ) (k : Fin M) (i : Fin (N + 1)) (p : ℝ≥0) :
    MemLp (fun ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) => |ω.1.1 k i|) p
      (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) := by
  have hg0 : MemLp (fun g : Fin M → Fin (N + 1) → ℝ => |g k i|) p
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) :=
    (memLp_coord_pi_gaussianReal i p).norm.comp_measurePreserving
      (measurePreserving_eval
        (fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) k)
  exact (hg0.comp_measurePreserving
    (measurePreserving_fst
      (μ := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1))).comp_measurePreserving
    (measurePreserving_fst
      (μ := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (ν := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))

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
          memLp_abs_fst_fst_interpDisorder N M k i p).const_mul _).add
        ((memLp_abs_fst_snd_interpDisorder N M k p).const_mul _)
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
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P, P_g, P_z, P_z']; infer_instance
  rcases m with _ | m
  · simp only [pow_zero, Nat.cast_zero, zero_mul, integral_const, probReal_univ, one_smul]
    exact hasDerivAt_const s 1
  obtain ⟨δ, hδ, hδ_bd⟩ := exists_Ioo_nhds_bound hs
  let U_nbhd : Set ℝ := Ioo (s - δ) (s + δ)
  have hU_nhds : U_nbhd ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have hs_mem : s ∈ U_nbhd := ⟨by linarith, by linarith⟩
  obtain ⟨hF'_m, hpt_δ⟩ := hasDerivAt_and_abs_le_log_interpPartition (N := N) (M := M)
    hu hB hD₁ q r hδ
  let γ₁ : Measure ℝ := gaussianReal 0 1
  let b_ω (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
    |D₁| * (1 / (2 * Real.sqrt δ)) *
      (∑ k : Fin M, ((Real.sqrt (N + 1 : ℕ))⁻¹ * (∑ i : Fin (N + 1), |ω.1.1 k i|) +
        Real.sqrt q * |ω.1.2 k|)) +
      (1 / (2 * Real.sqrt δ)) * ∑ i : Fin (N + 1), |ω.2 i| * Real.sqrt r
  let b_ξ (ξ : Fin M → ℝ) : ℝ :=
    |D₁| * (1 / (2 * Real.sqrt δ)) * ∑ k : Fin M, Real.sqrt (1 - q) * |ξ k|
  let B_const : ℝ := Real.exp (2 * M * B) * ∫ ξ, b_ξ ξ ∂(Measure.pi fun _ : Fin M => γ₁)
  have hB_const0 : 0 ≤ B_const :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => by dsimp only [b_ξ]; positivity)
  let dom_A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
    ((N : ℝ) + 1)⁻¹ *
      (((N : ℝ) + 1) * Real.log 2 + M * B + ∑ i : Fin (N + 1), |ω.2 i| * Real.sqrt r) + |a|
  let dom_prod (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
    ((m + 1 : ℕ) : ℝ) * ((N : ℝ) + 1)⁻¹ * ((b_ω ω + B_const) * dom_A ω ^ m)
  obtain ⟨hbω_2, -, -⟩ := memLp_interp_log_partition_and_deriv (N := N) (M := M)
    hu.continuous.measurable hB (D₁ := D₁) q r a δ hs.1.le 2
  obtain ⟨-, hdomA_2m, -⟩ := memLp_interp_log_partition_and_deriv (N := N) (M := M)
    hu.continuous.measurable hB (D₁ := D₁) q r a δ hs.1.le ((2 * m : ℕ) : ℝ≥0)
  have hdom_int : Integrable dom_prod P :=
    (MemLp.integrable_mul_pow (hbω_2.add (memLp_const B_const)) m hdomA_2m).const_mul _
  have hF_int {s' : ℝ} (hs' : s' ∈ U_nbhd) :
      Integrable (fun ω => (A s' ω - a) ^ (m + 1)) P := by
    have hs'0 : 0 ≤ s' := (hδ.trans_le (hδ_bd s' hs').1).le
    obtain ⟨-, -, hAmem⟩ := memLp_interp_log_partition_and_deriv (N := N) (M := M)
      hu.continuous.measurable hB (D₁ := D₁) q r a δ hs'0 ((m + 1 : ℕ) : ℝ≥0)
    exact MemLp.integrable_pow (m := m + 1) hAmem
  let F'_fn (t : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
    ((m + 1 : ℕ) : ℝ) * ((N : ℝ) + 1)⁻¹ *
      ((∫ x, ((∑ k : Fin M, S'_fn t ω x k * deriv u (S_fn t ω x k)) -
          (1 / (2 * Real.sqrt (1 - t))) *
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
        ∂(μ_s.tilted (E_s t ω))) * (A t ω - a) ^ m)
  have hF's_m : Measurable (F'_fn s) := by
    obtain ⟨hm_log, -⟩ := measurable_and_abs_log_interpPartition_le (N := N) (M := M)
      hu.continuous.measurable hB q r hs.1.le
    exact ((hF'_m s).mul (((hm_log.const_mul _).sub_const a).pow_const m)).const_mul _
  have hpt_deriv (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
      {t : ℝ} (ht : t ∈ U_nbhd) :
      HasDerivAt (fun τ => (A τ ω - a) ^ (m + 1)) (F'_fn t ω) t ∧
        ‖F'_fn t ω‖ ≤ dom_prod ω := by
    obtain ⟨ht1, ht2⟩ := hδ_bd t ht
    have ht0 : 0 ≤ t := (hδ.trans_le ht1).le
    obtain ⟨hd_log, hbd_deriv⟩ := hpt_δ ω ht1 ht2
    obtain ⟨-, hbd_log⟩ := measurable_and_abs_log_interpPartition_le (N := N) (M := M)
      hu.continuous.measurable hB q r ht0
    have hd_A : HasDerivAt (fun τ => A τ ω - a)
        (((N : ℝ) + 1)⁻¹ * ∫ x, ((∑ k : Fin M, S'_fn t ω x k * deriv u (S_fn t ω x k)) -
          (1 / (2 * Real.sqrt (1 - t))) *
            ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
          ∂(μ_s.tilted (E_s t ω))) t :=
      (hd_log.const_mul (((N : ℝ) + 1)⁻¹)).sub_const a
    refine ⟨(hd_A.pow (m + 1)).congr_deriv
      (by dsimp only [F'_fn]; simp only [Nat.add_sub_cancel]; ring), ?_⟩
    rw [Real.norm_eq_abs]
    dsimp only [F'_fn, dom_prod]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (m + 1)),
      abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (N : ℝ) + 1)), abs_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul hbd_deriv ?_ (by positivity)
      (add_nonneg (by dsimp only [b_ω]; positivity) hB_const0)) (by positivity)
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
    dsimp only [A, dom_A]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (N : ℝ) + 1))]
    exact mul_le_mul_of_nonneg_left (hbd_log ω) (by positivity)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun t ω => (A t ω - a) ^ (m + 1)) (F' := F'_fn) (s := U_nbhd) (bound := dom_prod)
    hU_nhds
    (Filter.eventually_of_mem hU_nhds fun _ ht => (hF_int ht).aestronglyMeasurable)
    (hF_int hs_mem) hF's_m.aestronglyMeasurable
    (ae_of_all _ fun ω t ht => (hpt_deriv ω ht).2)
    hdom_int
    (ae_of_all _ fun ω t ht => (hpt_deriv ω ht).1)).2
  refine hmain.congr_deriv ?_
  dsimp only [F'_fn]
  simp only [Nat.add_sub_cancel]
  rw [integral_const_mul]

/-! ### The derivative of one constraint field -/

/-- The derivative in `s` of one field of the interpolating Hamiltonian, multiplied by a number
`d` with `|d| ≤ D`, is at most an affine function of `|ξ|`, where `ξ` is the auxiliary variable of
the field. -/
private lemma abs_interp_field_deriv_mul_le {n : ℕ} (g : Fin n → ℝ) (σ : Fin n → ℤˣ)
    (q s z ξ : ℝ) {d D : ℝ} (hd : |d| ≤ D) :
    |((1 / (2 * Real.sqrt s)) * ((Real.sqrt n)⁻¹ * ∑ i, g i * ((σ i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) * d| ≤
      D * ((1 / (2 * Real.sqrt s)) * ((Real.sqrt n)⁻¹ * ∑ i, |g i|) +
          (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * |z|)) +
        D * ((1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - q)) * |ξ| := by
  have hspin : |∑ i, g i * ((σ i : ℤ) : ℝ)| ≤ ∑ i, |g i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
      rw [abs_mul, abs_unit_intCast, mul_one])
  have hfield : |Real.sqrt q * z + Real.sqrt (1 - q) * ξ| ≤
      Real.sqrt q * |z| + Real.sqrt (1 - q) * |ξ| :=
    (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)])
  rw [abs_mul, mul_comm]
  calc |d| * _ ≤ D * ((1 / (2 * Real.sqrt s)) * ((Real.sqrt n)⁻¹ * ∑ i, |g i|) +
        (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * |z| + Real.sqrt (1 - q) * |ξ|)) := by
        refine mul_le_mul hd ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
          ((abs_nonneg d).trans hd)
        · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          gcongr
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          gcongr
    _ = _ := by ring

/-- The derivative of one field, multiplied by `u'` at the field, is integrable under the
interpolating Gibbs measure, for every value of the disorder. -/
theorem integrable_interp_field_deriv_gibbs
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    (q r s : ℝ) (k : Fin M)
    (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k' : Fin M) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let S'_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k' : Fin M) : ℝ :=
      (1 / (2 * Real.sqrt s)) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k' : Fin M, u (S_fn ω x k')) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    Integrable (fun x => S'_fn ω x k * deriv u (S_fn ω x k)) (μ_s.tilted (E_s ω)) := by
  intro μ_s S_fn S'_fn E_s
  have hEm := measurable_interpEnergy_joint (L := N + 1) (M := M) hu.measurable s q r
  have hm := (measurable_interpFieldDeriv_joint (L := N + 1) (M := M) s q k).mul
    ((measurable_deriv u).comp (measurable_interpField_joint (L := N + 1) (M := M) s q k))
  exact integrable_tilted_of_abs_le_envelope (Measurable.of_uncurry_left hEm).aemeasurable
    (hm.comp (measurable_prodMk_left (x := ω))).aestronglyMeasurable
    ((integrable_const _).add
      (((integrable_abs_eval_pi_gaussianReal 0 1 k).comp_snd _).const_mul _))
    (ae_of_all _ (interpEnergy_le (fun x => hu.le x) s q r ω))
    (ae_of_all _ fun x => abs_interp_field_deriv_mul_le (n := N + 1) (ω.1.1 k) x.1 q s
      (ω.1.2 k) (x.2 k) (hu.abs_deriv_le_abs _))

/-- The Gibbs average of the derivative of one field, multiplied by `u'` at the field, is square
integrable in the disorder. The energy differs by at most `M |B|` from the energy of the spins
alone, so the auxiliary variable `ξ_k` keeps a bounded first moment
(`integral_tilted_prod_comp_snd_le`). -/
theorem memLp_two_interp_field_deriv_gibbs
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    (q r s : ℝ) (k : Fin M) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k' : Fin M) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let S'_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k' : Fin M) : ℝ :=
      (1 / (2 * Real.sqrt s)) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k' : Fin M, u (S_fn ω x k')) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    MemLp (fun ω => ∫ x, S'_fn ω x k * deriv u (S_fn ω x k) ∂(μ_s.tilted (E_s ω))) 2 P := by
  intro P_g P_z P_z' P μ_s S_fn S'_fn E_s
  have hEm_joint := measurable_interpEnergy_joint (L := N + 1) (M := M) hu.measurable s q r
  set c1 : ℝ := |D₁| * ((1 / (2 * Real.sqrt (1 - s))) * Real.sqrt (1 - q)) with hc1
  set c0 : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) → ℝ := fun ω =>
    |D₁| * ((1 / (2 * Real.sqrt s)) *
        ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i : Fin (N + 1), |ω.1.1 k i|) +
      (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * |ω.1.2 k|)) with hc0
  have hdom_L2 : MemLp (fun ω => c0 ω + c1 * (Real.exp (2 * (M * |B|)) *
      ∫ ξ : Fin M → ℝ, |ξ k| ∂(Measure.pi fun _ => gaussianReal 0 1))) 2 P := by
    refine MemLp.add (MemLp.const_mul ?_ |D₁|) (memLp_const _)
    exact ((memLp_finsetSum Finset.univ fun i _ =>
      memLp_abs_fst_fst_interpDisorder N M k i 2).const_mul _
      |>.const_mul _).add
      (((memLp_abs_fst_snd_interpDisorder N M k 2).const_mul _).const_mul _)
  have hm_k : Measurable fun ω =>
      ∫ x, S'_fn ω x k * deriv u (S_fn ω x k) ∂(μ_s.tilted (E_s ω)) :=
    measurable_integral_tilted_dep hEm_joint
      ((measurable_interpFieldDeriv_joint (L := N + 1) (M := M) s q k).mul
        ((measurable_deriv u).comp
          (measurable_interpField_joint (L := N + 1) (M := M) s q k)))
  refine hdom_L2.mono' hm_k.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have hprob_ω : IsProbabilityMeasure (μ_s.tilted (E_s ω)) :=
    isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu.measurable (fun x => hu.le x) s q r ω
  have hEm : Measurable (E_s ω) := Measurable.of_uncurry_left hEm_joint
  have hξ : Integrable (fun ξ : Fin M → ℝ => |ξ k|) (Measure.pi fun _ => gaussianReal 0 1) :=
    integrable_abs_eval_pi_gaussianReal 0 1 k
  have hξ_t : Integrable (fun x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) => c1 * |x.2 k|)
      (μ_s.tilted (E_s ω)) :=
    (integrable_tilted_of_ae_le hEm.aemeasurable
      (ae_of_all _ (interpEnergy_le (fun x => hu.le x) s q r ω)) (hξ.comp_snd _)).const_mul c1
  have hspin := integral_tilted_prod_comp_snd_le (μ := (Measure.count : Measure (Fin (N + 1) → ℤˣ)))
    (E₀ := fun τ => ∑ i, ((τ i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r)
    (measurable_of_finite _) Integrable.of_finite hEm (C := M * |B|) (fun x => by
      rw [add_sub_cancel_right]
      exact (Finset.abs_sum_le_card_mul_of_abs_le _ fun _ =>
        (hu.abs_le _).trans (le_abs_self B)).trans_eq (by simp)) (fun _ => abs_nonneg _) hξ
  rw [Real.norm_eq_abs]
  calc |∫ x, S'_fn ω x k * deriv u (S_fn ω x k) ∂(μ_s.tilted (E_s ω))|
      ≤ ∫ x, |S'_fn ω x k * deriv u (S_fn ω x k)| ∂(μ_s.tilted (E_s ω)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (c0 ω + c1 * |x.2 k|) ∂(μ_s.tilted (E_s ω)) :=
        integral_mono (integrable_interp_field_deriv_gibbs hu q r s k ω).abs
          ((integrable_const _).add hξ_t) fun x =>
          abs_interp_field_deriv_mul_le (n := N + 1) (ω.1.1 k) x.1 q s (ω.1.2 k) (x.2 k)
            (hu.abs_deriv_le_abs _)
    _ = c0 ω + c1 * ∫ x, |x.2 k| ∂(μ_s.tilted (E_s ω)) := by
        rw [integral_add (integrable_const _) hξ_t, integral_const, probReal_univ, one_smul,
          integral_const_mul]
    _ ≤ _ := by gcongr

end SpinGlasses

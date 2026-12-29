/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.ReplicaAverage
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Cavity.Overlap
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Disorder
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.Existence
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FreeEnergy.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.DotProductBound
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Geometry

/-!
# `∂p_N/∂β` is close to `(β/2) ∑ (ρ² - q²)` (proof of Theorem 1.12.3)

Combining the overlap form of `∂p_{N+1}/∂β` with the overlap bound of Theorem 1.12.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace SpinGlasses

variable {α : Type*} [MeasurableSpace α]

/-- **Pointwise algebra of the derivative of `p_N`**: the overlap form of the integrand differs from
`(β/2)(‖ρ‖² - ‖q‖²)` by an amount controlled by the squared overlap errors. -/
theorem abs_overlap_deriv_sub_quadratic_le {ι : Type*} [Fintype ι] {M β d s : ℝ} (hM : 0 < M)
    (hd : 0 ≤ d) (hs : 0 < s) (r q a b : ι → ℝ) (D0 D1 : ℝ) (hr : ∑ i, r i ^ 2 ≤ d ^ 2)
    (hq : ∑ i, q i ^ 2 ≤ d ^ 2) (hD : |D0 - D1| ≤ M * d ^ 2) :
    |M⁻¹ * (β * ((2 * M)⁻¹ * ((M ^ 2 * ∑ i, (a i + r i) ^ 2 - D0) -
        (M ^ 2 * ∑ i, (b i + q i) ^ 2 - D1)))) - β / 2 * (∑ i, r i ^ 2 - ∑ i, q i ^ 2)| ≤
      |β| / 2 * ((∑ i, a i ^ 2 + ∑ i, b i ^ 2) +
        d * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) / s + 2 * d * s) + |β| * d ^ 2 / (2 * M) := by
  have hcs {x : ι → ℝ} (hx : ∑ i, x i ^ 2 ≤ d ^ 2) (y : ι → ℝ) :
      |∑ i, x i * y i| ≤ d * ((∑ i, y i ^ 2) / s + s) / 2 := by
    simpa only [dotProduct, ← sq] using abs_dotProduct_le_mul_div_add_of_self_le hd hs
      (by simpa only [dotProduct, ← sq] using hx) y
  have h1 := hcs hr a
  have h2 := hcs hq b
  have hex : ∀ (c : ι → ℝ) (e : ι → ℝ), ∑ i, (c i + e i) ^ 2 =
      ∑ i, c i ^ 2 + 2 * ∑ i, e i * c i + ∑ i, e i ^ 2 := fun c e => by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : M⁻¹ * (β * ((2 * M)⁻¹ * ((M ^ 2 * ∑ i, (a i + r i) ^ 2 - D0) -
        (M ^ 2 * ∑ i, (b i + q i) ^ 2 - D1)))) - β / 2 * (∑ i, r i ^ 2 - ∑ i, q i ^ 2) =
      β / 2 * ((∑ i, a i ^ 2 + 2 * ∑ i, r i * a i) - (∑ i, b i ^ 2 + 2 * ∑ i, q i * b i)) -
        β * (2 * M ^ 2)⁻¹ * (D0 - D1) := by
    rw [hex a r, hex b q]
    field_simp
    ring
  rw [key]
  have hA : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD' : |β * (2 * M ^ 2)⁻¹ * (D0 - D1)| ≤ |β| * d ^ 2 / (2 * M) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * M ^ 2))]
    calc |β| * (2 * M ^ 2)⁻¹ * |D0 - D1| ≤ |β| * (2 * M ^ 2)⁻¹ * (M * d ^ 2) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ = |β| * d ^ 2 / (2 * M) := by field_simp
  refine (abs_sub _ _).trans (add_le_add ?_ hD')
  rw [abs_mul, show |β / 2| = |β| / 2 by rw [abs_div, abs_two]]
  have h3 : |(∑ i, a i ^ 2 + 2 * ∑ i, r i * a i) - (∑ i, b i ^ 2 + 2 * ∑ i, q i * b i)| ≤
      (∑ i, a i ^ 2 + ∑ i, b i ^ 2) + d * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) / s + 2 * d * s := by
    have e1 := (abs_le.1 h1)
    have e2 := (abs_le.1 h2)
    have f1 : d * ((∑ i, a i ^ 2) / s + s) / 2 = d * (∑ i, a i ^ 2 / s) / 2 + d * s / 2 := by
      rw [← Finset.sum_div]; ring
    have f2 : d * ((∑ i, b i ^ 2) / s + s) / 2 = d * (∑ i, b i ^ 2 / s) / 2 + d * s / 2 := by
      rw [← Finset.sum_div]; ring
    have f3 : d * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) / s =
        d * (∑ i, a i ^ 2 / s) + d * (∑ i, b i ^ 2 / s) := by
      rw [← Finset.sum_div, ← Finset.sum_div]; ring
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The integrand of `∂p_{N+1}/∂β` in terms of the squared overlap errors, pointwise. -/
noncomputable def skVectorFreeEnergyDerivIntegrand {d : ℕ} (ξ : α → Fin d → ℝ) (N : ℕ)
    (σ : Fin 2 → Fin (N + 1) → α) : ℝ :=
  (2 * ((N : ℝ) + 1))⁻¹ * ∑ u, ∑ v,
    (((∑ i, ξ (σ 0 i) u * ξ (σ 0 i) v) ^ 2 - ∑ i, (ξ (σ 0 i) u * ξ (σ 0 i) v) ^ 2) -
      ((∑ i, ξ (σ 0 i) u * ξ (σ 1 i) v) ^ 2 - ∑ i, (ξ (σ 0 i) u * ξ (σ 1 i) v) ^ 2))

omit [MeasurableSpace α] in
/-- The defining formula of `skVectorFreeEnergyDerivIntegrand`, for rewriting. -/
theorem skVectorFreeEnergyDerivIntegrand_def {d : ℕ} (ξ : α → Fin d → ℝ) (N : ℕ)
    (σ : Fin 2 → Fin (N + 1) → α) :
    skVectorFreeEnergyDerivIntegrand ξ N σ =
      (2 * ((N : ℝ) + 1))⁻¹ * ∑ u, ∑ v,
      (((∑ i, ξ (σ 0 i) u * ξ (σ 0 i) v) ^ 2 - ∑ i, (ξ (σ 0 i) u * ξ (σ 0 i) v) ^ 2) -
        ((∑ i, ξ (σ 0 i) u * ξ (σ 1 i) v) ^ 2 - ∑ i, (ξ (σ 0 i) u * ξ (σ 1 i) v) ^ 2)) := rfl

omit [MeasurableSpace α] in
/-- The diagonal terms `∑ᵤᵥ ∑ᵢ (ξ(σᵢ)ᵤ ξ(τᵢ)ᵥ)²` lie in `[0, M d²]`. -/
theorem sum_sq_spin_products_nonneg_le {d : ℕ} (ξ : α → Fin d → ℝ) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤
  d) (N : ℕ)
    (σ τ : Fin (N + 1) → α) :
    0 ≤ ∑ u, ∑ v, ∑ i, (ξ (σ i) u * ξ (τ i) v) ^ 2 ∧
      ∑ u, ∑ v, ∑ i, (ξ (σ i) u * ξ (τ i) v) ^ 2 ≤ ((N : ℝ) + 1) * (d : ℝ) ^ 2 := by
  refine ⟨Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg
    fun i _ => sq_nonneg _, ?_⟩
  have hi : ∀ i, ∑ u, ∑ v, (ξ (σ i) u * ξ (τ i) v) ^ 2 ≤ (d : ℝ) ^ 2 := fun i =>
    sum_sum_sq_spin_mul_le ξ hbound _ _
  calc ∑ u, ∑ v, ∑ i, (ξ (σ i) u * ξ (τ i) v) ^ 2 =
        ∑ u, ∑ i, ∑ v, (ξ (σ i) u * ξ (τ i) v) ^ 2 :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ i, ∑ u, ∑ v, (ξ (σ i) u * ξ (τ i) v) ^ 2 := Finset.sum_comm
    _ ≤ ∑ _i : Fin (N + 1), (d : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = ((N : ℝ) + 1) * (d : ℝ) ^ 2 := by simp

omit [MeasurableSpace α] in
/-- Pointwise bound for the integrand of `∂p_{N+1}/∂β` against `(β/2)(‖ρ‖²_F - ‖q‖²_F)`. -/
theorem abs_skVectorFreeEnergyDerivIntegrand_sub_le {d : ℕ} (ξ : α → Fin d → ℝ)
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (N : ℕ) {β s : ℝ} (hs : 0 < s)
    (r q : Fin d → Fin d → ℝ) (hr : ∑ u, ∑ v, r u v ^ 2 ≤ (d : ℝ) ^ 2)
    (hq : ∑ u, ∑ v, q u v ^ 2 ≤ (d : ℝ) ^ 2) (σ : Fin 2 → Fin (N + 1) → α) :
    |((N : ℝ) + 1)⁻¹ * (β * skVectorFreeEnergyDerivIntegrand ξ N σ) -
        β / 2 * (∑ u, ∑ v, r u v ^ 2 - ∑ u, ∑ v, q u v ^ 2)| ≤
      |β| / 2 * ((∑ u, ∑ v, skVectorOverlapDeviation ξ N 0 0 r u v σ ^ 2 +
          ∑ u, ∑ v, skVectorOverlapDeviation ξ N 0 1 q u v σ ^ 2) +
        d * (∑ u, ∑ v, skVectorOverlapDeviation ξ N 0 0 r u v σ ^ 2 +
          ∑ u, ∑ v, skVectorOverlapDeviation ξ N 0 1 q u v σ ^ 2) / s + 2 * d * s) +
        |β| * d ^ 2 / (2 * ((N : ℝ) + 1)) := by
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hS : ∀ (a b : Fin 2) (T : Fin d → Fin d → ℝ) (u v : Fin d),
      ∑ i, ξ (σ a i) u * ξ (σ b i) v =
        ((N : ℝ) + 1) * (skVectorOverlapDeviation ξ N a b T u v σ + T u v) := fun a b T u v => by
    simp only [skVectorOverlapDeviation_def]
    field_simp
    ring
  have h := abs_overlap_deriv_sub_quadratic_le (M := (N : ℝ) + 1) (β := β) (d := d) (s := s) hM hd
    hs
    (fun p : Fin d × Fin d => r p.1 p.2) (fun p => q p.1 p.2)
    (fun p => skVectorOverlapDeviation ξ N 0 0 r p.1 p.2 σ) (fun p => skVectorOverlapDeviation ξ N
      0 1 q p.1
        p.2 σ)
    (∑ u, ∑ v, ∑ i, (ξ (σ 0 i) u * ξ (σ 0 i) v) ^ 2)
    (∑ u, ∑ v, ∑ i, (ξ (σ 0 i) u * ξ (σ 1 i) v) ^ 2)
    (by simpa [Fintype.sum_prod_type] using hr) (by simpa [Fintype.sum_prod_type] using hq)
    (by
      have h0 := sum_sq_spin_products_nonneg_le ξ hbound N (σ 0) (σ 0)
      have h1 := sum_sq_spin_products_nonneg_le ξ hbound N (σ 0) (σ 1)
      rw [abs_le]
      constructor <;> linarith [h0.1, h0.2, h1.1, h1.2])
  simp only [Fintype.sum_prod_type] at h
  convert h using 3
  simp only [skVectorFreeEnergyDerivIntegrand_def]
  congr 3
  simp_rw [hS 0 0 r, hS 0 1 q]
  simp only [Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum]

theorem measurable_skVectorFreeEnergyDerivIntegrand {d : ℕ} (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (N : ℕ) :
    Measurable (skVectorFreeEnergyDerivIntegrand ξ N) := by
  simp only [funext (skVectorFreeEnergyDerivIntegrand_def ξ N)]
  have hc : ∀ (i : Fin (N + 1)) (a b : Fin 2) (u v : Fin d), Measurable fun σ : Fin 2 →
      Fin (N + 1) → α => ξ (σ a i) u * ξ (σ b i) v := fun i a b u v =>
    ((hξ u).comp ((measurable_pi_apply i).comp (measurable_pi_apply a))).mul
      ((hξ v).comp ((measurable_pi_apply i).comp (measurable_pi_apply b)))
  refine measurable_const.mul (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _
      => ?_)
  refine ((Finset.measurable_sum _ fun i _ => hc i 0 0 u v).pow_const 2 |>.sub
    (Finset.measurable_sum _ fun i _ => (hc i 0 0 u v).pow_const 2)).sub
    ((Finset.measurable_sum _ fun i _ => hc i 0 1 u v).pow_const 2 |>.sub
    (Finset.measurable_sum _ fun i _ => (hc i 0 1 u v).pow_const 2))

omit [MeasurableSpace α] in
/-- The integrand of `∂p_{N+1}/∂β` is bounded. -/
theorem exists_abs_skVectorFreeEnergyDerivIntegrand_le {d : ℕ} (ξ : α → Fin d → ℝ)
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (N : ℕ) : ∃ C : ℝ, ∀ σ, |skVectorFreeEnergyDerivIntegrand ξ
      N σ| ≤ C
        := by
  have hxx : ∀ a b u v, |ξ a u * ξ b v| ≤ d := abs_spin_mul_le ξ hbound
  set M : ℝ := (N : ℝ) + 1 with hM
  have hS : ∀ (a b : Fin 2) (σ : Fin 2 → Fin (N + 1) → α) (u v : Fin d),
      |∑ i, ξ (σ a i) u * ξ (σ b i) v| ≤ M * d := fun a b σ u v =>
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc ∑ i, |ξ (σ a i) u * ξ (σ b i) v| ≤ ∑ _i : Fin (N + 1), (d : ℝ) :=
            Finset.sum_le_sum fun i _ => hxx _ _ u v
        _ = M * d := by simp [hM])
  have hD : ∀ (a b : Fin 2) (σ : Fin 2 → Fin (N + 1) → α) (u v : Fin d),
      |∑ i, (ξ (σ a i) u * ξ (σ b i) v) ^ 2| ≤ M * d ^ 2 := fun a b σ u v =>
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc ∑ i, |(ξ (σ a i) u * ξ (σ b i) v) ^ 2| ≤ ∑ _i : Fin (N + 1), (d : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hxx _ _ u v) 2
        _ = M * d ^ 2 := by simp [hM])
  refine ⟨(2 * M)⁻¹ * ((d : ℝ) * d * (((M * d) ^ 2 + M * d ^ 2) + ((M * d) ^ 2 + M * d ^ 2))), fun
      σ => ?_⟩
  simp only [skVectorFreeEnergyDerivIntegrand_def]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * M))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
  have hterm : ∀ u v : Fin d, |((∑ i, ξ (σ 0 i) u * ξ (σ 0 i) v) ^ 2 -
      ∑ i, (ξ (σ 0 i) u * ξ (σ 0 i) v) ^ 2) -
      ((∑ i, ξ (σ 0 i) u * ξ (σ 1 i) v) ^ 2 - ∑ i, (ξ (σ 0 i) u * ξ (σ 1 i) v) ^ 2)| ≤
      ((M * d) ^ 2 + M * d ^ 2) + ((M * d) ^ 2 + M * d ^ 2) := fun u v => by
    have sq1 : ∀ a b : Fin 2, |(∑ i, ξ (σ a i) u * ξ (σ b i) v) ^ 2 -
        ∑ i, (ξ (σ a i) u * ξ (σ b i) v) ^ 2| ≤ (M * d) ^ 2 + M * d ^ 2 := fun a b =>
      (abs_sub _ _).trans (add_le_add (by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS a b σ u v) 2) (hD a b σ u v))
    exact (abs_sub _ _).trans (add_le_add (sq1 0 0) (sq1 0 1))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun v _ => hterm u v)).trans ?_
  simp [mul_assoc]
  nlinarith

/-- **`∂p_{N+1}/∂β` is close to `(β/2) ∑ (ρ² - q²)`** (the estimate in the proof of Theorem 1.12.3):
for a fixed point `(q, ρ)` of `T` and `β² d² ≤ 1/200`, with `ε = (8 d⁴ + 2 d²)/(N+1)` and any `s >
0`,
the derivative of the free energy of the vector SK model with `N + 1` sites is within
`|β|/2 (ε + d ε/s + 2 d s) + |β| d²/(2(N+1))` of `(β/2) ∑ (ρ² - q²)`. -/
theorem exists_hasDerivAt_skVectorFreeEnergy_abs_sub_le {d : ℕ} (μ : Measure α)
  [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ) (hβ' : β ^ 2 * (d : ℝ) ^ 2 ≤ 1 / 200) (N : ℕ)
    {x : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)} (hx : x ∈ skVectorFixedPointCone d)
    (hxf : skVectorFixedPointMap μ ξ β x = x) {s : ℝ} (hs : 0 < s) :
    ∃ V : ℝ, HasDerivAt (skVectorFreeEnergy μ ξ (N + 1)) V β ∧
      |V - β / 2 * (∑ u, ∑ v, x.2 u v ^ 2 - ∑ u, ∑ v, x.1 u v ^ 2)| ≤
        |β| / 2 * ((8 * (d : ℝ) ^ 4 + 2 * (d : ℝ) ^ 2) / ((N : ℝ) + 1) +
          d * ((8 * (d : ℝ) ^ 4 + 2 * (d : ℝ) ^ 2) / ((N : ℝ) + 1)) / s + 2 * d * s) +
          |β| * d ^ 2 / (2 * ((N : ℝ) + 1)) := by
  obtain ⟨hq2, hρ2⟩ := skVectorFixedPoint_sum_sq_le μ ξ hξ hbound β hx hxf
  have hW01m := measurable_sum_sq_skVectorOverlapDeviation (N := N) ξ hξ 0 1 x.1
  have hW00m := measurable_sum_sq_skVectorOverlapDeviation (N := N) ξ hξ 0 0 x.2
  have hW01b := abs_sum_sq_skVectorOverlapDeviation_le (N := N) ξ hbound 0 1 x.1
    (abs_entry_le_of_sum_sq_le x.1 hq2)
  have hW00b := abs_sum_sq_skVectorOverlapDeviation_le (N := N) ξ hbound 0 0 x.2
    (abs_entry_le_of_sum_sq_le x.2 hρ2)
  have hWm := hW00m.add hW01m
  have hWb (τ : Fin 2 → Fin (N + 1) → α) := (abs_add_le _ _).trans (add_le_add (hW00b τ) (hW01b τ))
  have hΦ := skVectorReplicaAverage_const_mul_add_const μ ξ hξ hbound N β (((N : ℝ) + 1)⁻¹ * β)
    (-(β / 2 * (∑ u, ∑ v, x.2 u v ^ 2 - ∑ u, ∑ v, x.1 u v ^ 2)))
    (measurable_skVectorFreeEnergyDerivIntegrand ξ hξ N)
    (exists_abs_skVectorFreeEnergyDerivIntegrand_le ξ hbound N)
  have hdom := skVectorReplicaAverage_const_mul_add_const μ ξ hξ hbound N β (|β| / 2 * (1 + d / s))
    (|β| / 2 * (2 * d * s) + |β| * d ^ 2 / (2 * ((N : ℝ) + 1))) hWm ⟨_, hWb⟩
  have hsum : _ ≤ (8 * (d : ℝ) ^ 4 + 2 * (d : ℝ) ^ 2) / ((N : ℝ) + 1) :=
    ((skVectorReplicaAverage_add μ ξ hξ hbound N β _ _ hW00m hW01m ⟨_, hW00b⟩ ⟨_, hW01b⟩).trans
      (add_comm _ _)).trans_le (sum_sq_skVectorOverlapDeviation_average_le μ ξ hξ hbound N β hβ' hx
        hxf)
  refine ⟨_, hasDerivAt_skVectorFreeEnergy μ ξ hξ hbound N β, ?_⟩
  have hbd := abs_skVectorReplicaAverage_le μ ξ hξ hbound N β
    (fun σ => ((N : ℝ) + 1)⁻¹ * β * skVectorFreeEnergyDerivIntegrand ξ N σ +
      -(β / 2 * (∑ u, ∑ v, x.2 u v ^ 2 - ∑ u, ∑ v, x.1 u v ^ 2))) _
    ((hWm.const_mul (|β| / 2 * (1 + d / s))).add_const
      (|β| / 2 * (2 * d * s) + |β| * d ^ 2 / (2 * ((N : ℝ) + 1))))
    ⟨_, fun τ => (abs_add_le _ _).trans (add_le_add_left
      (abs_mul_le_mul_of_abs_le le_rfl (hWb τ)) _)⟩ fun τ =>
    ((congrArg abs (by ring)).trans_le (abs_skVectorFreeEnergyDerivIntegrand_sub_le ξ hbound N
      (β := β) hs x.2 x.1 hρ2 hq2 τ)).trans_eq (by simp only [Pi.add_apply]; ring)
  rw [hΦ] at hbd
  have h0 : 0 ≤ |β| / 2 * (1 + d / s) := by positivity
  refine ((congrArg abs ?_).trans_le hbd).trans ((hdom.trans_le
    (add_le_add_left (mul_le_mul_of_nonneg_left hsum h0) _)).trans_eq (by ring))
  rw [skVectorReplicaAverage_def]
  simp only [skVectorFreeEnergyDerivIntegrand_def]
  ring

end SpinGlasses

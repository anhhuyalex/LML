/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPathModel

/-!
# Endpoints of the `(s, t)`-smart path

Talagrand Volume I, Section 2.4. At `t = 1` the smart path is the `s`-interpolating system (2.76)
with `N + 1` spins. At `t = 0` the last spin is decoupled from the other spins.

## Main statements

* `integral_interpSP_one_eq`: the average at `t = 1`;
* `integral_interpSP_zero_decoupled_and_last_spin_eq`: at `t = 0` two copies of the last spin
  contribute the factor `q`, and the average of `(ε₁ ε₂ - q)(R₁₂ - q)` is `(1 - q²) / (N + 1)`;
* `integral_interpSP_zero_old_spin_mul_sub_eq_zero`: `(ε₁ ε₂ - q) F` has mean zero at `t = 0` for
  a function `F` of the other spins.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

universe uR

/-! ### The endpoint `t = 1` -/

/-! ### Terminal identity `t = 1` and decoupled endpoint `t = 0` -/

/-- At `t = 1` the constraint field is the field of the `s`-interpolating system for the
configuration of all `N + 1` spins. -/
theorem interpSPField_one_eq {N M : ℕ} (s q : ℝ) (ω : InterpSPDisorder N M)
    (x : InterpSPState N M) (k : Fin M) :
    interpSPField s 1 q ω x k = √s * ((√(N + 1 : ℕ))⁻¹ * ∑ i,
        (Fin.snoc (ω.1.1.1 k) (ω.1.1.2 k) : Fin (N + 1) → ℝ) i *
          (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) x.1.1 x.1.2) i : ℤˣ) : ℝ)) +
      √(1 - s) * (√q * ω.1.2 k + √(1 - q) * x.2 k 1) := by
  rw [interpSPField_def, smartPathFieldNoAux_eq, normalized_constraint_field_snoc]
  simp

/-- **Terminal identity at `t = 1`:** the `(s, t = 1)` smart-path average of any spin-only
observable equals the `s`-interpolating Gibbs average (2.76). -/
theorem integral_interpSP_one_eq {N M : ℕ} {R : Type uR} [Fintype R]
    {u : ℝ → ℝ} (hu : Measurable u) (s q r : ℝ) (v : ℝ≥0)
    (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_s := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    ∫ ω, ∫ x : R → InterpSPState N M,
        F (fun l => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x l).1.1 (x l).1.2)
        ∂(Measure.pi fun _ : R => (interpSPBase N M).tilted (interpSPEnergy u s 1 q r ω))
        ∂(interpSPDisorder N M v) =
      ∫ ω, ∫ σ : R → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ), F (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => μ_s.tilted (E_s ω)) ∂P_s := by
  intro P_g P_z P_z' P_s μ_s E_s
  let Tz (ω : InterpSPDisorder N M) :
      ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) :=
    ((((MeasurableEquiv.piCongrRight fun _ : Fin M => MeasurableEquiv.finSuccProd ℝ N).trans
      (MeasurableEquiv.arrowProdEquivProdArrow (Fin N → ℝ) ℝ (Fin M))).symm ω.1.1, ω.1.2),
      (MeasurableEquiv.finSuccProd ℝ N).symm (ω.2.1, ω.2.2.2))
  let Tξ (x : InterpSPState N M) : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) :=
    ((MeasurableEquiv.finSuccProd ℤˣ N).symm x.1, fun k => x.2 k 1)
  have hTz : MeasurePreserving Tz (interpSPDisorder N M v) P_s := by
    rw [interpSPDisorder_def]
    exact ((measurePreserving_pi_finSuccProd (fun _ : Fin M => gaussianReal 0 1) N).symm.prod
      (.id _)).prod ((measurePreserving_finSuccProd (gaussianReal 0 1) N).symm.comp
        ((MeasurePreserving.id _).prod measurePreserving_snd))
  have hTξ : MeasurePreserving Tξ (interpSPBase N M) μ_s := by
    rw [interpSPBase_def]
    exact (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv.measurePreserving_count.prod
      (measurePreserving_pi _ _ fun _ => measurePreserving_eval _ 1)
  have hE : Measurable fun p : (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
      ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) => E_s p.1 p.2 :=
    (Finset.measurable_sum _ fun k _ => hu.comp (by fun_prop)).add (by fun_prop)
  have h := integral_integral_pi_tilted_comp_of_map_eq (R := R) hTz.measurable hTξ.measurable
    hTz.map_eq hTξ.map_eq (h := fun _ σ => F fun l => (σ l).1) (γ := E_s)
    ((measurable_of_finite F).comp (by fun_prop)) hE
  simp only [Tξ, MeasurableEquiv.finSuccProd_symm_apply] at h
  rw [← h]
  congr! 5 with ω _
  have hrow k : (Tz ω).1.1 k = Fin.snoc (ω.1.1.1 k) (ω.1.1.2 k) :=
    MeasurableEquiv.finSuccProd_symm_apply N (ω.1.1.1 k, ω.1.1.2 k)
  refine congrArg _ (funext fun x => ?_)
  simp only [E_s, hrow, interpSPEnergy_def, interpSPField_one_eq]
  simp only [Tz, MeasurableEquiv.finSuccProd_symm_apply]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, sub_self, Real.sqrt_zero]
  ring

/-! ### The endpoint `t = 0` -/

/-- Integrating out the two auxiliary coordinates `ξ_{k, 0}, ξ_{k, 1}` per constraint reduces any
spin-only replica average under `interpSPBase` to a finite `Measure.count.tilted` average. -/
private lemma integral_pi_interpSP_auxiliary {N M : ℕ} {R : Type uR} [Fintype R]
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s t q r : ℝ) (ω : InterpSPDisorder N M) (F : (R → PerceptronSpin N) → ℝ) :
    ∫ x : R → InterpSPState N M, F (fun l => (x l).1)
      ∂(Measure.pi fun _ : R => (interpSPBase N M).tilted (interpSPEnergy u s t q r ω)) =
    ∫ σ : R → PerceptronSpin N, F σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted (fun σ : PerceptronSpin N =>
        ((∑ i : Fin N, ((σ.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2.1 i * Real.sqrt r) +
          ((σ.2 : ℤ) : ℝ) *
            (Real.sqrt (1 - t) * ω.2.2.1 + Real.sqrt (1 - s) * ω.2.2.2 * Real.sqrt r)) +
        ∑ k : Fin M, Real.log (∫ ξ : Fin 2 → ℝ,
          Real.exp (u (Real.sqrt s * (smartPathFieldNoAux t (ω.1.1, ω.2.2.1) (σ, 0) k +
              Real.sqrt ((1 - t) / (N + 1)) * ξ 0) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ 1)))
          ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1)))) := by
  have hE_eq : interpSPEnergy u s t q r ω = fun p : PerceptronSpin N × (Fin M → Fin 2 → ℝ) =>
      ((∑ i : Fin N, ((p.1.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2.1 i * Real.sqrt r) +
        ((p.1.2 : ℤ) : ℝ) *
          (Real.sqrt (1 - t) * ω.2.2.1 + Real.sqrt (1 - s) * ω.2.2.2 * Real.sqrt r)) +
      ∑ k : Fin M, u (interpSPField s t q ω p k) := by
    funext p; simp only [interpSPEnergy_def]; ring
  rw [hE_eq, interpSPBase]
  exact integral_pi_tilted_count_prod_sum
    (fun _ : Fin M => Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
    (fun σ : PerceptronSpin N =>
      (∑ i : Fin N, ((σ.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2.1 i * Real.sqrt r) +
        ((σ.2 : ℤ) : ℝ) *
          (Real.sqrt (1 - t) * ω.2.2.1 + Real.sqrt (1 - s) * ω.2.2.2 * Real.sqrt r))
    (fun σ k ξ => u (Real.sqrt s * (smartPathFieldNoAux t (ω.1.1, ω.2.2.1) (σ, 0) k +
        Real.sqrt ((1 - t) / (N + 1)) * ξ 0) +
      Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ 1)))
    (fun σ k => hu.comp (by fun_prop)) (fun _ => B) (fun _ _ _ => hB _) F

/-- **Two independent Gaussian fields add up:** `y + √(1 - s) z √r` with `y ~ 𝒩(0, s r)` and
`z ~ 𝒩(0, 1)` independent has the law of `z √r`. -/
theorem integral_comp_add_sqrt_one_sub_mul_mul_sqrt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {r : ℝ}
    (hr : 0 ≤ r) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ p : ℝ × ℝ, F (p.1 + √(1 - s) * p.2 * √r)
        ∂((gaussianReal 0 (s * r).toNNReal).prod (gaussianReal 0 1)) =
      ∫ z, F (z * √r) ∂gaussianReal 0 1 := by
  have h2 := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (√(1 - s) * √r)
  have h1 := map_prod_add_gaussianReal (HasLaw.id (μ := gaussianReal 0 (s * r).toNNReal)) h2
  have h3 := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (√r)
  have hv : (s * r).toNNReal + (.mk ((√(1 - s) * √r) ^ 2) (sq_nonneg _) * 1) =
      (.mk ((√r) ^ 2) (sq_nonneg _) * 1 : ℝ≥0) := by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mk, mul_one, mul_pow,
      Real.coe_toNNReal _ (mul_nonneg hs.1 hr), Real.sq_sqrt hr, Real.sq_sqrt (sub_nonneg.2 hs.2)]
    ring
  rw [mul_zero, add_zero, hv] at h1
  rw [mul_zero] at h3
  have hmap := h1.trans h3.map_eq.symm
  have hl := integral_map (μ := (gaussianReal 0 (s * r).toNNReal).prod (gaussianReal 0 1))
    (φ := fun p => id p.1 + √(1 - s) * √r * id p.2) (by fun_prop) hF.aestronglyMeasurable
  rw [hmap, integral_map (by fun_prop) hF.aestronglyMeasurable] at hl
  simpa only [id, mul_comm (√r), mul_right_comm _ (√r)] using hl.symm

/-- **Two copies of the last spin at `t = 0`:** they are independent of the other spins, and
contribute the factor `q = 𝔼 tanh²(z √r)`. -/
theorem integral_interpSP_zero_mul_last_spins {N M : ℕ}
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r)
    {q : ℝ} (hq : q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1)
    (F_old : (Fin 2 → Fin N → ℤˣ) → ℝ) :
    ∫ ω, ∫ x : Fin 2 → InterpSPState N M,
        (F_old (fun l => (x l).1.1) * ((((x 0).1.2 : ℤ) : ℝ) * (((x 1).1.2 : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : Fin 2 => (interpSPBase N M).tilted (interpSPEnergy u s 0 q r ω))
        ∂(interpSPDisorder N M (s * r).toNNReal) =
      q * ∫ ω, ∫ x : Fin 2 → InterpSPState N M, F_old (fun l => (x l).1.1)
        ∂(Measure.pi fun _ : Fin 2 => (interpSPBase N M).tilted (interpSPEnergy u s 0 q r ω))
        ∂(interpSPDisorder N M (s * r).toNNReal) := by
  let A (g : Fin M → Fin N → ℝ) (z : Fin M → ℝ) (z' : Fin N → ℝ) (ρ : Fin N → ℤˣ) : ℝ :=
    (∑ i : Fin N, ((ρ i : ℤ) : ℝ) * √(1 - s) * z' i * √r) +
      ∑ k : Fin M, Real.log (∫ ξ : Fin 2 → ℝ,
        Real.exp (u (√s * ((√(N + 1 : ℕ))⁻¹ * (∑ i, g k i * ((ρ i : ℤ) : ℝ)) +
          √(1 / (N + 1)) * ξ 0) + √(1 - s) * (√q * z k + √(1 - q) * ξ 1)))
        ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1))
  let J (ω : (((Fin M → Fin N → ℝ) × (Fin M → ℝ)) × (Fin M → ℝ)) × (Fin N → ℝ)) : ℝ :=
    ∫ ρ, F_old ρ ∂(Measure.pi fun _ : Fin 2 =>
      Measure.count.tilted (A ω.1.1.1 ω.1.2 ω.2))
  have hI (I : Finset (Fin 2)) (ω : InterpSPDisorder N M) :
      ∫ x : Fin 2 → InterpSPState N M,
        F_old (fun l => (x l).1.1) * ∏ l ∈ I, (((x l).1.2 : ℤˣ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => (interpSPBase N M).tilted (interpSPEnergy u s 0 q r ω)) =
      Real.tanh (ω.2.2.1 + √(1 - s) * ω.2.2.2 * √r) ^ I.card * J (ω.1, ω.2.1) := by
    rw [integral_pi_interpSP_auxiliary hu hB s 0 q r ω
      fun σ => F_old (fun l => (σ l).1) * ∏ l ∈ I, (((σ l).2 : ℤˣ) : ℝ),
      ← integral_pi_count_tilted_decoupled_spin]
    congr! 5 with _ σ
    simp only [A, smartPathFieldNoAux_eq, sub_zero, zero_div, Real.sqrt_zero, zero_mul, add_zero,
      Real.sqrt_one, one_mul]
    ring
  have h2 := hI Finset.univ
  have h0 := hI ∅
  simp only [Fin.prod_univ_two, Finset.card_univ, Fintype.card_fin] at h2
  simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero, one_mul] at h0
  simp_rw [h2, h0]
  have he := (measurePreserving_prodAssoc (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
    gaussianReal 0 1).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)) (Measure.pi fun _ : Fin N => gaussianReal 0 1)
    ((gaussianReal 0 (s * r).toNNReal).prod (gaussianReal 0 1)))
  have ht := integral_comp_add_sqrt_one_sub_mul_mul_sqrt hs hr0 (F := fun x => Real.tanh x ^ 2)
    (by fun_prop)
  rw [interpSPDisorder_def, ← he.integral_comp', ← he.integral_comp', hq, ← ht]
  have h3 := integral_fun_fst (μ := (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
    gaussianReal 0 1).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod (Measure.pi fun _ : Fin N =>
      gaussianReal 0 1)) (ν := (gaussianReal 0 (s * r).toNNReal).prod (gaussianReal 0 1)) J
  rw [probReal_univ, one_smul] at h3
  exact (integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)).trans ((integral_prod_mul J
    fun p : ℝ × ℝ => Real.tanh (p.1 + √(1 - s) * p.2 * √r) ^ 2).trans
    ((mul_comm _ _).trans (congrArg (_ * ·) h3.symm)))

/-- **Decoupled centering at `t = 0` along the `(s, t)`-smart path:**
`ν_{0,s}((ε₁ ε₂ - q) F_old) = 0` for any function `F_old` of the first `N` spin coordinates. -/
theorem integral_interpSP_zero_old_spin_mul_sub_eq_zero {N M : ℕ}
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r)
    {q : ℝ} (hq : q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1)
    (F_old : (Fin 2 → Fin N → ℤˣ) → ℝ) :
    let v : ℝ≥0 := (s * r).toNNReal
    ∫ ω, ∫ x : Fin 2 → InterpSPState N M,
        ((((x 0).1.2 : ℤ) : ℝ) * (((x 1).1.2 : ℤ) : ℝ) - q) * F_old (fun l => (x l).1.1)
        ∂(Measure.pi fun _ : Fin 2 => (interpSPBase N M).tilted (interpSPEnergy u s 0 q r ω))
        ∂(interpSPDisorder N M v) = 0 := by
  intro v
  obtain ⟨ν, hν, h⟩ := exists_isProbabilityMeasure_integral_interpSP_eq (N := N) (M := M)
    (R := Fin 2) hu hB s 0 q r v
  have h1 := integral_interpSP_zero_mul_last_spins (M := M) hu hB hs hr0 hq F_old
  have e1 := h fun σ => F_old (fun l => (σ l).1) * ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))
  have e2 := h fun σ => F_old (fun l => (σ l).1)
  have e3 := h fun σ => (((σ 0).2 : ℤ) * ((σ 1).2 : ℤ) - q) * F_old (fun l => (σ l).1)
  rw [e1, e2] at h1
  rw [e3, ← sub_eq_zero.2 h1, ← integral_const_mul, ← integral_sub .of_finite .of_finite]
  exact integral_congr_ae (ae_of_all _ fun σ => by ring)

/-- **Decoupled endpoint `t = 0` for the `(s, t)`-interpolating smart path:**
when `s ∈ [0, 1]`, `r ≥ 0`, `v = (s * r).toNNReal`, and `q = 𝔼 tanh²(z √r)`, the `t = 0` average of
`f = (ε₁ ε₂ - q)(R_{1,2} - q)` equals `(1 - q²) / (N + 1)`. -/
theorem integral_interpSP_zero_last_spin_eq {N M : ℕ}
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r)
    {q : ℝ} (hq : q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1) :
    let v : ℝ≥0 := (s * r).toNNReal
    let R_spin (a b : PerceptronSpin N) : ℝ :=
      ((∑ i, ((a.1 i : ℤ) : ℝ) * ((b.1 i : ℤ) : ℝ)) +
        ((a.2 : ℤ) : ℝ) * ((b.2 : ℤ) : ℝ)) / (N + 1)
    ∫ ω, ∫ x : Fin 2 → InterpSPState N M,
        ((((x 0).1.2 : ℤ) : ℝ) * (((x 1).1.2 : ℤ) : ℝ) - q) *
          (R_spin (x 0).1 (x 1).1 - q)
        ∂(Measure.pi fun _ : Fin 2 => (interpSPBase N M).tilted (interpSPEnergy u s 0 q r ω))
        ∂(interpSPDisorder N M v) =
      (1 - q ^ 2) / (N + 1) := by
  intro v R_spin
  obtain ⟨ν, hν, h⟩ := exists_isProbabilityMeasure_integral_interpSP_eq (N := N) (M := M)
    (R := Fin 2) hu hB s 0 q r v
  let S (σ : Fin 2 → PerceptronSpin N) : ℝ := (((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ)
  let T (ρ : Fin 2 → Fin N → ℤˣ) : ℝ :=
    (∑ i, ((ρ 0 i : ℤ) : ℝ) * ((ρ 1 i : ℤ) : ℝ)) / (N + 1) - q
  have h1 := integral_interpSP_zero_mul_last_spins (N := N) (M := M) hu hB hs hr0 hq
    fun _ => 1
  have h2 := integral_interpSP_zero_old_spin_mul_sub_eq_zero (M := M) hu hB hs hr0 hq T
  have e1 := h fun σ => 1 * S σ
  have e2 := h fun σ => (S σ - q) * T fun l => (σ l).1
  have e3 := h fun _ => 1
  have e4 := h fun σ => (S σ - q) * (R_spin (σ 0) (σ 1) - q)
  dsimp only [S] at h1 h2 e1 e2 e3 e4
  rw [e1, e3] at h1
  rw [e2] at h2
  rw [e4]
  have hS σ : S σ * S σ = 1 := by
    simp only [S, mul_mul_mul_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hpt σ : (S σ - q) * (R_spin (σ 0) (σ 1) - q) =
      (S σ - q) * T (fun l => (σ l).1) + ((N : ℝ) + 1)⁻¹ * (1 - q * (1 * S σ)) := by
    simp only [R_spin, T]
    linear_combination ((N : ℝ) + 1)⁻¹ * hS σ
  dsimp only [S] at hpt
  simp_rw [hpt]
  rw [integral_add .of_finite .of_finite, h2, integral_const_mul,
    integral_sub .of_finite .of_finite, integral_const_mul, h1]
  simp
  ring

/-- **Decoupling at `t = 0` for any old-spin observable along the `(s, t)`-smart path:**
when `s ∈ [0, 1]`, `r ≥ 0`, `v = (s * r).toNNReal`, and `q = 𝔼 tanh²(z √r)`, the `t = 0` average of
`(ε₁ ε₂ - q) F_old(ρ₁, ρ₂)` vanishes (`ν_{0,s}(F_old · ε₁ ε₂) = q · ν_{0,s}(F_old)`), and the
`t = 0` average of `(ε₁ ε₂ - q)(R_{1,2} - q)` equals `(1 - q²) / (N + 1)`. -/
theorem integral_interpSP_zero_decoupled_and_last_spin_eq {N M : ℕ}
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r)
    {q : ℝ} (hq : q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1) :
    let v : ℝ≥0 := (s * r).toNNReal
    let R_spin (a b : PerceptronSpin N) : ℝ :=
      ((∑ i, ((a.1 i : ℤ) : ℝ) * ((b.1 i : ℤ) : ℝ)) +
        ((a.2 : ℤ) : ℝ) * ((b.2 : ℤ) : ℝ)) / (N + 1)
    (∀ F_old : (Fin 2 → Fin N → ℤˣ) → ℝ,
      ∫ ω, ∫ x : Fin 2 → InterpSPState N M,
        (F_old (fun l => (x l).1.1) * ((((x 0).1.2 : ℤ) : ℝ) * (((x 1).1.2 : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : Fin 2 => (interpSPBase N M).tilted (interpSPEnergy u s 0 q r ω))
        ∂(interpSPDisorder N M v) =
      q * ∫ ω, ∫ x : Fin 2 → InterpSPState N M, F_old (fun l => (x l).1.1)
        ∂(Measure.pi fun _ : Fin 2 => (interpSPBase N M).tilted (interpSPEnergy u s 0 q r ω))
        ∂(interpSPDisorder N M v)) ∧
    (∫ ω, ∫ x : Fin 2 → InterpSPState N M,
        ((((x 0).1.2 : ℤ) : ℝ) * (((x 1).1.2 : ℤ) : ℝ) - q) *
          (R_spin (x 0).1 (x 1).1 - q)
        ∂(Measure.pi fun _ : Fin 2 => (interpSPBase N M).tilted (interpSPEnergy u s 0 q r ω))
        ∂(interpSPDisorder N M v) =
      (1 - q ^ 2) / (N + 1)) := by
  exact ⟨integral_interpSP_zero_mul_last_spins hu hB hs hr0 hq,
    integral_interpSP_zero_last_spin_eq hu hB hs hr0 hq⟩

end SpinGlasses

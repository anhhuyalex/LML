/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance

/-!
# The Lindeberg replacement trick and the Efron--Stein inequality

Krzakala--Zdeborová, Exercise 2.1 (items 1--3).  Let `ω = (xᵢ, x'ᵢ)ᵢ` be a point of the product
`∏ᵢ (Ω × Ω)` with the product measure `P = ⨂ᵢ (μᵢ ⊗ μᵢ)`, so that `X = (xᵢ)` and `X' = (x'ᵢ)` are
independent with the same law `⨂ᵢ μᵢ`.  The *mixed ensembles* `X_(k) = (x'₀, …, x'_{k-1}, x_k, …)`
interpolate between `X_(0) = X` and `X_(n) = X'`, and `X^{(k)}` is `X` with the `k`-th coordinate
replaced by `x'_k`.

* `lindebergHybrid k`: the mixed ensemble `X_(k)`.
* `variance_eq_integral_mul_sub`: `Var f(X) = 𝔼 [f(X) (f(X) - f(X'))]`.
* `sum_integral_mul_sub_eq`: the telescoping
  `𝔼 [f(X) (f(X) - f(X'))] = ∑ₖ 𝔼 [f(X) (f(X_(k)) - f(X_(k+1)))]`.
* `integral_mul_sub_eq`: `𝔼 [f(X) (f(X_(k)) - f(X_(k+1)))] = 𝔼 [f(X^{(k)}) (f(X_(k+1)) - f(X_(k)))]`
  `= ½ 𝔼 [(f(X) - f(X^{(k)})) (f(X_(k)) - f(X_(k+1)))]`.
* `integral_mul_sub_le`: `𝔼 [f(X) (f(X_(k)) - f(X_(k+1)))] ≤ ½ 𝔼 [(f(X) - f(X^{(k)}))²]`.
* `variance_le_half_sum_integral_sq_sub`: **the Efron--Stein inequality**.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset

namespace MeasureTheory

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **The mixed ensemble** `X_(k)`: the first `k` coordinates from `X'`, the others from `X`. -/
def lindebergHybrid (k : ℕ) (ω : Fin n → Ω × Ω) : Fin n → Ω :=
  fun i => if i.val < k then (ω i).2 else (ω i).1

/-- `X^{(k)}`: `X` with its `k`-th coordinate replaced by that of `X'`. -/
def lindebergReplace (k : Fin n) (ω : Fin n → Ω × Ω) : Fin n → Ω :=
  update (lindebergHybrid 0 ω) k (ω k).2

/-- Swapping the two copies at the coordinates satisfying `s`. -/
def lindebergSwap (s : Fin n → Prop) [DecidablePred s] :
    (Fin n → Ω × Ω) ≃ᵐ (Fin n → Ω × Ω) where
  toFun ω i := if s i then (ω i).swap else ω i
  invFun ω i := if s i then (ω i).swap else ω i
  left_inv ω := by funext i; by_cases h : s i <;> simp [h]
  right_inv ω := by funext i; by_cases h : s i <;> simp [h]
  measurable_toFun := measurable_pi_iff.2 fun i => by
    change Measurable fun x : Fin n → Ω × Ω => if s i then (x i).swap else x i
    by_cases h : s i
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply i).snd.prodMk (measurable_pi_apply i).fst
    · simp only [h, ↓reduceIte]
      exact measurable_pi_apply i
  measurable_invFun := measurable_pi_iff.2 fun i => by
    change Measurable fun x : Fin n → Ω × Ω => if s i then (x i).swap else x i
    by_cases h : s i
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply i).snd.prodMk (measurable_pi_apply i).fst
    · simp only [h, ↓reduceIte]
      exact measurable_pi_apply i

theorem lindebergSwap_apply (s : Fin n → Prop) [DecidablePred s] (ω : Fin n → Ω × Ω) (i : Fin n) :
    lindebergSwap s ω i = if s i then (ω i).swap else ω i := rfl

theorem measurePreserving_lindebergSwap (μ : Fin n → Measure Ω) [∀ i, SigmaFinite (μ i)]
    (s : Fin n → Prop) [DecidablePred s] :
    MeasurePreserving (lindebergSwap s) (Measure.pi fun i => (μ i).prod (μ i))
      (Measure.pi fun i => (μ i).prod (μ i)) :=
  measurePreserving_pi (fun i => (μ i).prod (μ i)) (fun i => (μ i).prod (μ i))
    (f := fun i (p : Ω × Ω) => if s i then p.swap else p) fun i => by
      by_cases h : s i
      · simp only [h, ↓reduceIte]
        exact Measure.measurePreserving_swap (μ := μ i) (ν := μ i)
      · simp only [h, ↓reduceIte]
        exact MeasurePreserving.id _

omit [MeasurableSpace Ω] in
theorem lindebergHybrid_zero (ω : Fin n → Ω × Ω) : lindebergHybrid 0 ω = fun i => (ω i).1 := by
  funext i; simp [lindebergHybrid]

omit [MeasurableSpace Ω] in
theorem lindebergHybrid_card (ω : Fin n → Ω × Ω) : lindebergHybrid n ω = fun i => (ω i).2 := by
  funext i; simp [lindebergHybrid, i.2]

theorem lindebergHybrid_swap_lt (k : ℕ) (ω : Fin n → Ω × Ω) :
    lindebergHybrid 0 (lindebergSwap (fun i : Fin n => i.val < k) ω) = lindebergHybrid k ω := by
  funext i
  by_cases h : i.val < k <;> simp [lindebergHybrid, lindebergSwap_apply, h]

theorem lindebergReplace_swap_lt (k : Fin n) (ω : Fin n → Ω × Ω) :
    lindebergReplace k (lindebergSwap (fun i : Fin n => i.val < k.val) ω) =
      lindebergHybrid (k.val + 1) ω := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [lindebergReplace, lindebergHybrid, lindebergSwap_apply]
  · have : (i.val < k.val + 1) ↔ (i.val < k.val) := by
      constructor
      · intro h
        exact lt_of_le_of_ne (Nat.lt_succ_iff.1 h) fun h' => hi (Fin.ext h')
      · intro h; omega
    rw [lindebergReplace, update_of_ne hi, lindebergHybrid_swap_lt]
    simp [lindebergHybrid, this]

theorem lindebergHybrid_swap_eq (k : Fin n) (ω : Fin n → Ω × Ω) :
    lindebergHybrid 0 (lindebergSwap (fun i : Fin n => i = k) ω) = lindebergReplace k ω := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [lindebergReplace, lindebergHybrid, lindebergSwap_apply]
  · simp [lindebergReplace, hi, lindebergHybrid, lindebergSwap_apply]

theorem lindebergReplace_swap_eq (k : Fin n) (ω : Fin n → Ω × Ω) :
    lindebergReplace k (lindebergSwap (fun i : Fin n => i = k) ω) = lindebergHybrid 0 ω := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [lindebergReplace, lindebergHybrid, lindebergSwap_apply]
  · simp [lindebergReplace, hi, lindebergHybrid, lindebergSwap_apply]

theorem lindebergHybrid_swap_eq_self (k : Fin n) (ω : Fin n → Ω × Ω) :
    lindebergHybrid k.val (lindebergSwap (fun i : Fin n => i = k) ω) =
      lindebergHybrid (k.val + 1) ω := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [lindebergHybrid, lindebergSwap_apply]
  · have : (i.val < k.val + 1) ↔ (i.val < k.val) := by
      constructor
      · intro h
        exact lt_of_le_of_ne (Nat.lt_succ_iff.1 h) fun h' => hi (Fin.ext h')
      · intro h; omega
    simp [lindebergHybrid, hi, lindebergSwap_apply, this]

theorem lindebergHybrid_succ_swap_eq (k : Fin n) (ω : Fin n → Ω × Ω) :
    lindebergHybrid (k.val + 1) (lindebergSwap (fun i : Fin n => i = k) ω) =
      lindebergHybrid k.val ω := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [lindebergHybrid, lindebergSwap_apply]
  · have : (i.val < k.val + 1) ↔ (i.val < k.val) := by
      constructor
      · intro h
        exact lt_of_le_of_ne (Nat.lt_succ_iff.1 h) fun h' => hi (Fin.ext h')
      · intro h; omega
    simp [lindebergHybrid, hi, lindebergSwap_apply, this]

section Integral

variable (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]

/-- The product law of the pair of copies. -/
noncomputable abbrev lindebergLaw : Measure (Fin n → Ω × Ω) := Measure.pi fun i => (μ i).prod (μ i)

omit [MeasurableSpace Ω] in
/-- Integrating a function of a measure preserving map. -/
theorem integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {ν : Measure β} {g : α → β} (hg : MeasurePreserving g P ν) {φ : β → ℝ}
    (hφ : AEStronglyMeasurable φ ν) : ∫ ω, φ (g ω) ∂P = ∫ y, φ y ∂ν := by
  rw [← hg.map_eq] at hφ ⊢
  exact (integral_map hg.aemeasurable hφ).symm

theorem measurePreserving_lindebergHybrid_zero :
    MeasurePreserving (lindebergHybrid (n := n) (Ω := Ω) 0) (lindebergLaw μ)
      (Measure.pi μ) := by
  have h := (measurePreserving_fst (μ := Measure.pi μ) (ν := Measure.pi μ)).comp
    (measurePreserving_arrowProdEquivProdArrow Ω Ω (Fin n) μ μ)
  convert h using 1
  funext ω
  rw [lindebergHybrid_zero]
  rfl

theorem measurePreserving_lindebergHybrid (k : ℕ) :
    MeasurePreserving (lindebergHybrid (n := n) (Ω := Ω) k) (lindebergLaw μ) (Measure.pi μ) := by
  have h := (measurePreserving_lindebergHybrid_zero μ).comp
    (measurePreserving_lindebergSwap μ (fun i : Fin n => i.val < k))
  convert h using 1
  funext ω
  exact (lindebergHybrid_swap_lt k ω).symm

theorem measurePreserving_lindebergReplace (k : Fin n) :
    MeasurePreserving (lindebergReplace k) (lindebergLaw μ) (Measure.pi μ) := by
  have h := (measurePreserving_lindebergHybrid_zero μ).comp
    (measurePreserving_lindebergSwap μ (fun i : Fin n => i = k))
  convert h using 1
  funext ω
  exact (lindebergHybrid_swap_eq k ω).symm

variable {μ} {f : (Fin n → Ω) → ℝ}

theorem memLp_comp_lindebergHybrid (hf : MemLp f 2 (Measure.pi μ)) (k : ℕ) :
    MemLp (fun ω => f (lindebergHybrid k ω)) 2 (lindebergLaw μ) :=
  hf.comp_measurePreserving (measurePreserving_lindebergHybrid μ k)

theorem memLp_comp_lindebergReplace (hf : MemLp f 2 (Measure.pi μ)) (k : Fin n) :
    MemLp (fun ω => f (lindebergReplace k ω)) 2 (lindebergLaw μ) :=
  hf.comp_measurePreserving (measurePreserving_lindebergReplace μ k)

/-- **Lindeberg, step 1**: `Var f(X) = 𝔼 [f(X) (f(X) - f(X'))]` for independent copies. -/
theorem variance_eq_integral_mul_sub (hf : MemLp f 2 (Measure.pi μ)) :
    variance f (Measure.pi μ) = ∫ ω, f (lindebergHybrid 0 ω) *
      (f (lindebergHybrid 0 ω) - f (lindebergHybrid n ω)) ∂lindebergLaw μ := by
  have hX := memLp_comp_lindebergHybrid hf 0
  have hX' := memLp_comp_lindebergHybrid hf n
  have h1 : ∫ ω, f (lindebergHybrid 0 ω) * f (lindebergHybrid 0 ω) ∂lindebergLaw μ =
      ∫ x, f x ^ 2 ∂Measure.pi μ := by
    simp only [← sq]
    exact integral_comp_measurePreserving (φ := fun x => f x ^ 2)
      (measurePreserving_lindebergHybrid_zero μ) (hf.aestronglyMeasurable.pow 2)
  have h2 : ∫ ω, f (lindebergHybrid 0 ω) * f (lindebergHybrid n ω) ∂lindebergLaw μ =
      (∫ x, f x ∂Measure.pi μ) ^ 2 := by
    have hmp := measurePreserving_arrowProdEquivProdArrow Ω Ω (Fin n) μ μ
    have := integral_comp_measurePreserving (φ := fun q : (Fin n → Ω) × (Fin n → Ω) =>
      f q.1 * f q.2) hmp
      ((hf.aestronglyMeasurable.comp_fst (ν := Measure.pi μ)).mul
        (hf.aestronglyMeasurable.comp_snd (μ := Measure.pi μ)))
    rw [integral_prod_mul, ← sq] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk,
      Equiv.arrowProdEquivProdArrow_apply]
    rw [lindebergHybrid_zero, lindebergHybrid_card]
  have i1 : Integrable (fun ω => f (lindebergHybrid 0 ω) * f (lindebergHybrid 0 ω))
      (lindebergLaw μ) := hX.integrable_mul hX
  have i2 : Integrable (fun ω => f (lindebergHybrid 0 ω) * f (lindebergHybrid n ω))
      (lindebergLaw μ) := hX.integrable_mul hX'
  simp only [mul_sub]
  rw [integral_sub i1 i2, h1, h2, variance_eq_sub hf]
  rfl

/-- **Lindeberg, step 2**: the telescoping decomposition over the hybrid samples. -/
theorem variance_eq_sum_integral_mul_sub (hf : MemLp f 2 (Measure.pi μ)) :
    variance f (Measure.pi μ) = ∑ k : Fin n, ∫ ω, f (lindebergHybrid 0 ω) *
      (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)) ∂lindebergLaw μ := by
  have hX := memLp_comp_lindebergHybrid hf 0
  rw [variance_eq_integral_mul_sub hf, ← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [← mul_sum, ← Finset.sum_range fun k => f (lindebergHybrid k ω) -
      f (lindebergHybrid (k + 1) ω), Finset.sum_range_sub']
  · intro k _
    exact hX.integrable_mul ((memLp_comp_lindebergHybrid hf k).sub
      (memLp_comp_lindebergHybrid hf (k.val + 1)))

/-- **Lindeberg, step 3**: the second moment of the increment does not depend on the position
of the hybrid. -/
theorem integral_sq_hybrid_sub_eq (k : Fin n) :
    ∫ ω, (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)) ^ 2 ∂lindebergLaw μ =
      ∫ ω, (f (lindebergHybrid 0 ω) - f (lindebergReplace k ω)) ^ 2 ∂lindebergLaw μ := by
  rw [← (measurePreserving_lindebergSwap μ (fun i : Fin n => i.val < k.val)).integral_comp'
    (fun ω => (f (lindebergHybrid 0 ω) - f (lindebergReplace k ω)) ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [lindebergHybrid_swap_lt, lindebergReplace_swap_lt]

/-- **Lindeberg, step 4**: swapping the `k`-th pair gives
`𝔼 f(X)(f(h_k) - f(h_{k+1})) = ½ 𝔼 (f(X) - f(X^{(k)}))(f(h_k) - f(h_{k+1}))`. -/
theorem integral_mul_hybrid_sub_eq (hf : MemLp f 2 (Measure.pi μ)) (k : Fin n) :
    ∫ ω, f (lindebergHybrid 0 ω) *
        (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)) ∂lindebergLaw μ =
      (∫ ω, (f (lindebergHybrid 0 ω) - f (lindebergReplace k ω)) *
        (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)) ∂lindebergLaw μ) / 2 := by
  have hE := (memLp_comp_lindebergHybrid hf k).sub (memLp_comp_lindebergHybrid hf (k.val + 1))
  have h0 := memLp_comp_lindebergHybrid hf 0
  have hR := memLp_comp_lindebergReplace hf k
  have hswap := (measurePreserving_lindebergSwap μ (fun i : Fin n => i = k)).integral_comp'
    (fun ω => f (lindebergHybrid 0 ω) *
      (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)))
  have hswap' : ∫ ω, f (lindebergHybrid 0 ω) *
        (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)) ∂lindebergLaw μ =
      -∫ ω, f (lindebergReplace k ω) *
        (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)) ∂lindebergLaw μ := by
    rw [← hswap, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [lindebergHybrid_swap_eq, lindebergHybrid_swap_eq_self,
      lindebergHybrid_succ_swap_eq]
    ring
  have i0 : Integrable (fun ω => f (lindebergHybrid 0 ω) *
      (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω))) (lindebergLaw μ) :=
    h0.integrable_mul hE
  have iR : Integrable (fun ω => f (lindebergReplace k ω) *
      (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω))) (lindebergLaw μ) :=
    hR.integrable_mul hE
  simp only [sub_mul]
  rw [integral_sub i0 iR]
  linarith

/-- **Lindeberg, step 5**: Cauchy–Schwarz in the form `|uv| ≤ (u² + v²) / 2`. -/
theorem integral_mul_hybrid_sub_le (hf : MemLp f 2 (Measure.pi μ)) (k : Fin n) :
    ∫ ω, f (lindebergHybrid 0 ω) *
        (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)) ∂lindebergLaw μ ≤
      (∫ ω, (f (lindebergHybrid 0 ω) - f (lindebergReplace k ω)) ^ 2 ∂lindebergLaw μ) / 2 := by
  have hE := (memLp_comp_lindebergHybrid hf k).sub (memLp_comp_lindebergHybrid hf (k.val + 1))
  have hD := (memLp_comp_lindebergHybrid hf 0).sub (memLp_comp_lindebergReplace hf k)
  rw [integral_mul_hybrid_sub_eq hf k]
  have iD : Integrable (fun ω => (f (lindebergHybrid 0 ω) - f (lindebergReplace k ω)) ^ 2)
      (lindebergLaw μ) := hD.integrable_sq
  have iE : Integrable (fun ω =>
      (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)) ^ 2) (lindebergLaw μ) :=
    hE.integrable_sq
  have hle : ∫ ω, (f (lindebergHybrid 0 ω) - f (lindebergReplace k ω)) *
        (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)) ∂lindebergLaw μ ≤
      ∫ ω, ((f (lindebergHybrid 0 ω) - f (lindebergReplace k ω)) ^ 2 +
        (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)) ^ 2) / 2
          ∂lindebergLaw μ := by
    refine integral_mono (hD.integrable_mul hE)
      ((iD.add iE).div_const 2) fun ω => ?_
    nlinarith [sq_nonneg ((f (lindebergHybrid 0 ω) - f (lindebergReplace k ω)) -
      (f (lindebergHybrid k ω) - f (lindebergHybrid (k.val + 1) ω)))]
  rw [integral_div, integral_add iD iE,
    integral_sq_hybrid_sub_eq k] at hle
  linarith

/-- **Efron–Stein inequality** (Exercise 2.1, via the Lindeberg replacement trick):
`Var f(X) ≤ ½ ∑ₖ 𝔼 (f(X) - f(X^{(k)}))²`, where `X^{(k)}` is `X` with the `k`-th coordinate
replaced by an independent copy. -/
theorem variance_le_half_sum_integral_sq_sub (hf : MemLp f 2 (Measure.pi μ)) :
    variance f (Measure.pi μ) ≤ (∑ k : Fin n,
      ∫ ω, (f (lindebergHybrid 0 ω) - f (lindebergReplace k ω)) ^ 2 ∂lindebergLaw μ) / 2 := by
  rw [variance_eq_sum_integral_mul_sub hf, Finset.sum_div]
  exact Finset.sum_le_sum fun k _ => integral_mul_hybrid_sub_le hf k

end Integral

end MeasureTheory

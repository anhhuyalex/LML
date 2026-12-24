/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingHamiltonian
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPath
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Gibbs.JointReplicaLaw
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityComparison

/-!
# The last constraint along the `s`-interpolating path (Talagrand Section 2.4)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.4, Eq. (2.84), and the
two tools for the empirical variance of `u'`: the constraints are exchangeable, and the last
constraint is almost independent of the others.

For `N + 1` spins and `M` constraints at load `α = M / (N + 1)`, write
$$f(\sigma^1, \sigma^2) =
  \frac{1}{N + 1} \sum_{k < M} u'(S_{k, s}^1)\,u'(S_{k, s}^2) - r.$$

## Main declarations

* `SpinGlasses.abs_deriv_interpolating_pressure_add_le_cauchy_schwarz`: Eq. (2.84), Cauchy-Schwarz
  bound separating the pressure derivative error into the overlap second moment and the empirical
  variance of `u'`.
* `SpinGlasses.integral_interpolating_constraint_swap`: the constraints are exchangeable under the
  averaged interpolating Gibbs measure.
* `SpinGlasses.integral_integral_interpolating_succ_eq_new_field`: the average with `M + 1`
  constraints is the average with `M` constraints and one new field.
* `SpinGlasses.exists_abs_integral_last_constraint_mul_le`: in the average with an observable of the
  first `M` constraints, `u'(S_M^{r₁}) u'(S_M^{r₂})` can be replaced by `r̂(q)`.

Lemma 2.4.3, the bound of the empirical variance, is the case `k = 1` of Theorem 2.5.2. It is
`SpinGlasses.integral_interpolating_deriv_empirical_variance_le` in the module
`EmpiricalVarianceHighMoments`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-! ### Notation for the interpolating system with `L` spins and `M` constraints -/

/-- The disorder: the rows `g`, the shared Gaussians `z` and the external field `z'`. -/
local notation "Ω[" M ", " L "]" => ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)

/-- The states: the spins and the auxiliary coordinates. -/
local notation "𝓢[" M ", " L "]" => (Fin L → ℤˣ) × (Fin M → ℝ)

/-- The Gaussian law of the disorder. -/
local notation "ℙ[" M ", " L "]" => Measure.prod (Measure.prod
  (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin L => gaussianReal 0 1)
  (Measure.pi fun _ : Fin M => gaussianReal 0 1)) (Measure.pi fun _ : Fin L => gaussianReal 0 1)

/-- The reference measure of the states. -/
local notation "μ[" M ", " L "]" => Measure.prod (Measure.count : Measure (Fin L → ℤˣ))
  (Measure.pi fun _ : Fin M => gaussianReal 0 1)

/-- The interpolating field of the constraint `k`. -/
local notation "S[" L ", " s ", " q "](" ω ", " x ", " k ")" =>
  Real.sqrt s * ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, Prod.fst (Prod.fst ω) k i *
    ((Prod.fst x i : ℤ) : ℝ)) +
    Real.sqrt (1 - s) * (Real.sqrt q * Prod.snd (Prod.fst ω) k +
      Real.sqrt (1 - q) * Prod.snd x k)

/-- The interpolating energy. -/
local notation "E[" M ", " L ", " u ", " s ", " q ", " r "](" ω ", " x ")" =>
  (∑ k : Fin M, u S[L, s, q](ω, x, k)) +
    ∑ i : Fin L, ((Prod.fst x i : ℤ) : ℝ) * Real.sqrt (1 - s) * Prod.snd ω i * Real.sqrt r

/-- The interpolating Gibbs law of one replica. -/
local notation "ν[" M ", " L ", " u ", " s ", " q ", " r "](" ω ")" =>
  Measure.tilted μ[M, L] fun x : 𝓢[M, L] => E[M, L, u, s, q, r](ω, x)

section CauchySchwarz

/-- The observable `(N + 1)⁻¹ ∑_k u'(a_k) u'(b_k) - r` is bounded when `|u'| ≤ D₁`. -/
theorem abs_empVar_obs_le {N M : ℕ} {u : ℝ → ℝ} {D₁ : ℝ} (hD : ∀ x, |deriv u x| ≤ D₁)
    (r : ℝ) (a b : Fin M → ℝ) :
    |((N : ℝ) + 1)⁻¹ * ∑ k : Fin M, deriv u (a k) * deriv u (b k) - r| ≤
      ((M : ℝ) / ((N : ℝ) + 1)) * |D₁| ^ 2 + |r| := by
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
  have hsum : |∑ k : Fin M, deriv u (a k) * deriv u (b k)| ≤ (M : ℝ) * |D₁| ^ 2 := by
    refine ((Finset.abs_sum_le_card_mul_of_abs_le _ (C := |D₁| ^ 2) fun k => ?_).trans_eq
      (by simp))
    rw [abs_mul, sq]
    exact mul_le_mul ((hD _).trans (le_abs_self D₁)) ((hD _).trans (le_abs_self D₁))
      (abs_nonneg _) (abs_nonneg D₁)
  calc ((N : ℝ) + 1)⁻¹ * |∑ k : Fin M, deriv u (a k) * deriv u (b k)|
      ≤ ((N : ℝ) + 1)⁻¹ * ((M : ℝ) * |D₁| ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((M : ℝ) / ((N : ℝ) + 1)) * |D₁| ^ 2 := by ring

/-- Joint measurability of the two-replica observable `c * ∑_k u'(S_k(x⁰)) u'(S_k(x¹)) - r`
from joint measurability of each field `S_k`. -/
private lemma measurable_empVar_obs_joint {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {M : ℕ} (u : ℝ → ℝ) (c r : ℝ) {S : Ω → X → Fin M → ℝ}
    (hS : ∀ k, Measurable fun p : Ω × X => S p.1 p.2 k) :
    Measurable fun p : Ω × (Fin 2 → X) =>
      c * ∑ k : Fin M, deriv u (S p.1 (p.2 0) k) * deriv u (S p.1 (p.2 1) k) - r := by
  have hS_l (l : Fin 2) (k : Fin M) :
      Measurable fun p : Ω × (Fin 2 → X) => S p.1 (p.2 l) k :=
    (hS k).comp (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))
  refine ((Finset.measurable_sum _ fun k _ => ?_).const_mul _).sub_const r
  exact ((measurable_deriv u).comp (hS_l 0 k)).mul ((measurable_deriv u).comp (hS_l 1 k))

/-- **Eq. (2.84): Cauchy-Schwarz bound on the regrouped `s`-interpolating pressure derivative.**
If `p'(s)` satisfies `hasDerivAt_interpolating_pressure_regrouped` (so `s ∈ (0, 1)`, `q ∈ [0, 1]`,
`r ≥ 0`), then by the Cauchy-Schwarz inequality under the joint law of the
disorder and the two replicas,
`|p'(s) + (r / 2)(1 - q)| ≤ (1 / 2) * ν_s((R_{1,2} - q)²)^{1/2} * ν_s(f²)^{1/2}`. -/
theorem abs_deriv_interpolating_pressure_add_le_cauchy_schwarz
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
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
    let E_s (s' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (S_fn s' ω x k)) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s') * ω.2 i * Real.sqrt r
    let ν_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :=
      μ_s.tilted (E_s s ω)
    let R_obs (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)
    let f (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (((N : ℝ) + 1)⁻¹ * ∑ k : Fin M, deriv u (S_fn s ω (σ 0) k) * deriv u (S_fn s ω (σ 1) k)) - r
    ∃ d,
      HasDerivAt
        (fun s' => ((N : ℝ) + 1)⁻¹ * ∫ ω, Real.log (∫ x, Real.exp (E_s s' ω x) ∂μ_s) ∂P) d s ∧
      |d + (r / 2) * (1 - q)| ≤
        (1 / 2) *
          (∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              (R_obs σ - q) ^ 2 ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P) ^ (1 / (2 : ℝ)) *
          (∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              (f ω σ) ^ 2 ∂(Measure.pi fun _ : Fin 2 => ν_s ω) ∂P) ^ (1 / (2 : ℝ)) := by
  intro P_g P_z P_z' P μ_s S_fn E_s ν_s R_obs f
  refine ⟨_, hasDerivAt_interpolating_pressure_regrouped (N := N) (M := M) hu hq hr0 hs, ?_⟩
  obtain ⟨Q, hQ, hQi⟩ := exists_isProbabilityMeasure_forall_integral_integral_pi_tilted_eq
    (ι := Fin 2) (measurable_interpEnergy_joint (L := N + 1) (M := M) hu.measurable s q r)
    ℙ[M, N + 1] (isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu.measurable hu.le s q r)
  have hX : Measurable fun p : Ω[M, N + 1] × (Fin 2 → 𝓢[M, N + 1]) => R_obs p.2 - q :=
    by fun_prop
  have hF : Measurable fun p : Ω[M, N + 1] × (Fin 2 → 𝓢[M, N + 1]) => f p.1 p.2 :=
    measurable_empVar_obs_joint u ((N : ℝ) + 1)⁻¹ r (S := S_fn s)
      fun k => measurable_interpField_joint (L := N + 1) (M := M) s q k
  have hXb (σ) : |R_obs σ - q| ≤ 2 := abs_spin_overlap_sub_le_two hq (σ 0).1 (σ 1).1
  have hFb (ω) (σ : Fin 2 → 𝓢[M, N + 1]) :=
    abs_empVar_obs_le (N := N) hu.abs_deriv_le r (S_fn s ω (σ 0)) (S_fn s ω (σ 1))
  have hsq {b x : ℝ} (hx : |x| ≤ b) : ‖x ^ 2‖ ≤ b ^ 2 :=
    (norm_pow x 2).trans_le (pow_le_pow_left₀ (norm_nonneg x) hx 2)
  have h0 (G : Ω[M, N + 1] × (Fin 2 → 𝓢[M, N + 1]) → ℝ) : 0 ≤ ∫ p, G p ^ 2 ∂Q :=
    integral_nonneg fun _ => sq_nonneg _
  have h := abs_integral_mul_le_of_integral_sq_le
    (MemLp.of_bound (p := 2) hX.aestronglyMeasurable 2 (.of_forall fun p => hXb p.2))
    (MemLp.of_bound (p := 2) hF.aestronglyMeasurable _ (.of_forall fun p => hFb p.1 p.2))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sq_sqrt (h0 _)).ge (Real.sq_sqrt (h0 _)).ge
  rw [← hQi (G := fun _ σ => (R_obs σ - q) ^ 2) (hX.pow_const 2)
      fun _ σ => hsq (hXb σ), ← hQi (G := fun ω σ => f ω σ ^ 2) (hF.pow_const 2)
      fun ω σ => hsq (hFb ω σ), ← hQi (G := fun ω σ => (R_obs σ - q) * f ω σ)
      (hX.mul hF) fun ω σ => abs_mul_le_mul_of_abs_le (hXb σ) (hFb ω σ)] at h
  rw [sub_add_eq_add_sub, neg_mul, neg_add_cancel, zero_sub, abs_neg, abs_mul,
    abs_of_pos one_half_pos, mul_assoc, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left h one_half_pos.le

end CauchySchwarz

section Exchangeability

variable {L M : ℕ} {ι : Type*} [Fintype ι] {u : ℝ → ℝ}

/-- **The constraints can be permuted.** Exchanging the constraints `j₁` and `j₂` in the disorder
and in the states does not change the average of a function of all interpolating fields. -/
theorem integral_interpolating_constraint_swap (hu : Measurable u) (s q r : ℝ) (j₁ j₂ : Fin M)
    {Ψ : (ι → Fin M → ℝ) → ℝ} (hΨ : Measurable Ψ) :
    ∫ ω, ∫ σ : ι → 𝓢[M, L], Ψ (fun l j => S[L, s, q](ω, σ l, Equiv.swap j₁ j₂ j))
        ∂(Measure.pi fun _ : ι => ν[M, L, u, s, q, r](ω)) ∂ℙ[M, L] =
      ∫ ω, ∫ σ : ι → 𝓢[M, L], Ψ (fun l j => S[L, s, q](ω, σ l, j))
        ∂(Measure.pi fun _ : ι => ν[M, L, u, s, q, r](ω)) ∂ℙ[M, L] := by
  have hS : Measurable fun p : Ω[M, L] × (ι → 𝓢[M, L]) =>
      Ψ fun l j => S[L, s, q](p.1, p.2 l, j) :=
    hΨ.comp (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun j =>
      measurable_interpField_replica_joint s q j l)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
    ((measurePreserving_interpConstraintDisorderSwap (L := L) j₁
      j₂).integral_comp_of_aestronglyMeasurable (measurable_integral_pi_tilted (μ := μ[M, L])
        (measurable_interpEnergy_joint hu s q r) hS).aestronglyMeasurable)
  have hν : ν[M, L, u, s, q, r](interpConstraintDisorderSwap j₁ j₂ ω) =
      ν[M, L, u, s, q, r](ω).map (interpConstraintStateSwap j₁ j₂) := by
    rw [map_tilted_measurableEquiv (interpConstraintStateSwap j₁ j₂)
      (measurePreserving_interpConstraintStateSwap j₁ j₂)]
    congr 1; funext x
    dsimp only [Function.comp_apply]
    rw [interpConstraintStateSwap_symm_apply]
    dsimp only [interpConstraintDisorderSwap]
    congr 1
    rw [← Equiv.sum_comp (Equiv.swap j₁ j₂)]
    exact Finset.sum_congr rfl fun _ _ => by simp
  dsimp only
  rw [hν, integral_pi_map_equiv _ (interpConstraintStateSwap j₁ j₂)]
  simp [interpConstraintDisorderSwap, interpConstraintStateSwap_apply]

end Exchangeability

/-- The standard Gaussian law of a vector with the index set `K`. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

/-- The coefficients of the row and of the shared Gaussian of a constraint in its field. -/
local notation "X[" L ", " s ", " q "]" => fun τ : Fin L → ℤˣ =>
  Sum.elim (fun i : Fin L => Real.sqrt s * (Real.sqrt (L : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
    fun _ : Unit => Real.sqrt (1 - s) * Real.sqrt q

/-- The coefficient of the auxiliary coordinate of a constraint in its field. -/
local notation "b[" s ", " q "]" => fun _ : Unit => Real.sqrt (1 - s) * Real.sqrt (1 - q)

section LastConstraint

/-- **The last constraint as a new field.** The average over the disorder and the replicas of the
interpolating system with `M + 1` constraints, of a function of the first `M` constraints and of the
last field, is the average for the system with `M` constraints to which the term `u (S)` is added in
the energy. Here `S` is the scalar product of a new standard Gaussian vector, shared by the
replicas, with a vector that depends on the spins, plus `√(1 - s) √(1 - q) ξ` with a new standard
Gaussian variable `ξ` that the replicas do not share. -/
theorem integral_integral_interpolating_succ_eq_new_field {L M : ℕ} {R : Type*} [Fintype R]
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B) (s q r : ℝ)
    {Ψ : Ω[M, L] → (R → 𝓢[M, L]) → (R → ℝ) → ℝ}
    (hΨ : Measurable fun p : Ω[M, L] × (R → 𝓢[M, L]) × (R → ℝ) => Ψ p.1 p.2.1 p.2.2) :
    ∫ ω, ∫ σ : R → 𝓢[M + 1, L], Ψ ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2)
        (fun l => ((σ l).1, Fin.init (σ l).2)) (fun l => S[L, s, q](ω, σ l, Fin.last M))
        ∂(Measure.pi fun _ : R => ν[M + 1, L, u, s, q, r](ω)) ∂ℙ[M + 1, L] =
      ∫ p : Ω[M, L] × (Fin L ⊕ Unit → ℝ), ∫ a : R → 𝓢[M, L] × (Unit → ℝ),
        Ψ p.1 (fun l => (a l).1) (fun l => X[L, s, q] (a l).1.1 ⬝ᵥ p.2 + b[s, q] ⬝ᵥ (a l).2)
        ∂(Measure.pi fun _ : R => (ν[M, L, u, s, q, r](p.1).prod γ[Unit]).tilted
          fun x => u (X[L, s, q] x.1.1 ⬝ᵥ p.2 + b[s, q] ⬝ᵥ x.2))
        ∂(ℙ[M, L].prod γ[Fin L ⊕ Unit]) := by
  have hS := measurable_dotProduct_label_add_dotProduct_label (K_aux := Unit)
    (measurable_fst : Measurable (Prod.fst : 𝓢[M, L] → Fin L → ℤˣ)) X[L, s, q] fun _ => b[s, q]
  have hφ := ((MeasurePreserving.id μ[M, L]).prod (measurePreserving_funUnique
    (gaussianReal 0 1) Unit).symm).comp (measurePreserving_interpStateLastSplit L M)
  have hfield (ω : Ω[M + 1, L]) (x : 𝓢[M + 1, L]) : S[L, s, q](ω, x, Fin.last M) =
      X[L, s, q] x.1 ⬝ᵥ Sum.elim (ω.1.1 (Fin.last M)) (fun _ => ω.1.2 (Fin.last M)) +
        b[s, q] ⬝ᵥ fun _ => x.2 (Fin.last M) := by
    rw [sumElim_dotProduct_sumElim]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    rw [mul_add, ← add_assoc, ← mul_assoc, ← mul_assoc]
    refine congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) rfl) rfl
    ring
  refine Eq.trans ?_ (integral_integral_pi_tilted_eq_of_split _ _ μ[M, L] γ[Unit]
    (measurable_interpEnergy_joint hu s q r)
    (fun ω => integrable_exp_of_ae_le (measurable_interpEnergy_slice hu s q r ω).aemeasurable
      (ae_of_all _ (interpEnergy_le hB s q r ω)))
    (measurePreserving_interpConstraintDisorder_lastSplit L M) hφ
    (V := fun w x => u (X[L, s, q] x.1.1 ⬝ᵥ w + b[s, q] ⬝ᵥ x.2)) (hu.comp hS)
    (E' := fun ω x => E[M + 1, L, u, s, q, r](ω, x)) (fun ω x => ?_)
    (G := fun p a => Ψ p.1 (fun l => (a l).1)
      (fun l => X[L, s, q] (a l).1.1 ⬝ᵥ p.2 + b[s, q] ⬝ᵥ (a l).2))
    (hΨ.comp ((measurable_fst.comp measurable_fst).prodMk (Measurable.prodMk (by fun_prop)
      (Measurable.of_eval fun l => hS.comp (by fun_prop : Measurable fun p :
        (Ω[M, L] × (Fin L ⊕ Unit → ℝ)) × (R → 𝓢[M, L] × (Unit → ℝ)) => (p.1.2, p.2 l)))))))
  · simp only [Function.comp_apply, interpStateLastSplit_apply, hfield]
    rfl
  · rw [Fin.sum_univ_castSucc, hfield, add_right_comm]
    simp only [Function.comp_apply, interpStateLastSplit_apply]
    rfl

/-- The field of a constraint has the variance one, and its covariance for two replicas differs from
`q` by at most the distance of the overlap from `q`. -/
private lemma interp_field_dotProducts {N : ℕ} {s q : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    (∀ τ, X[N + 1, s, q] τ ⬝ᵥ X[N + 1, s, q] τ + b[s, q] ⬝ᵥ b[s, q] = 1) ∧
      ∀ τ τ', |q - X[N + 1, s, q] τ ⬝ᵥ X[N + 1, s, q] τ'| ≤
        |((N : ℝ) + 1)⁻¹ * ∑ i, ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ) - q| := by
  have hX (τ τ' : Fin (N + 1) → ℤˣ) : X[N + 1, s, q] τ ⬝ᵥ X[N + 1, s, q] τ' =
      s * (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ)) + (1 - s) * q := by
    have hL : (Real.sqrt (N + 1 : ℕ))⁻¹ * (Real.sqrt (N + 1 : ℕ))⁻¹ = ((N : ℝ) + 1)⁻¹ := by
      rw [Real.inv_sqrt_mul_self (Nat.cast_nonneg _), Nat.cast_succ]
    rw [sumElim_dotProduct_sumElim]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) ?_
    · linear_combination (Real.sqrt (N + 1 : ℕ))⁻¹ ^ 2 * ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ) *
        Real.mul_self_sqrt hs.1 + s * ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ) * hL
    · linear_combination q * Real.mul_self_sqrt (sub_nonneg.2 hs.2) +
        Real.sqrt (1 - s) ^ 2 * Real.mul_self_sqrt hq.1
  refine ⟨fun τ => ?_, fun τ τ' => ?_⟩
  · have h1 : ∑ i, ((τ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ) = (N : ℝ) + 1 := by simp [← sq]
    rw [hX, h1, inv_mul_cancel₀ (by positivity)]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
    linear_combination (1 - q) * Real.mul_self_sqrt (sub_nonneg.2 hs.2) +
      Real.sqrt (1 - s) ^ 2 * Real.mul_self_sqrt (sub_nonneg.2 hq.2)
  · rw [hX, abs_sub_comm, show ∀ a : ℝ, s * a + (1 - s) * q - q = s * (a - q) by intro a; ring,
      abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2

/-- **The last constraint is almost independent of the others.** Let `f` be a bounded measurable
observable of any finite number of replicas that depends only on the first `M` constraints (their
disorder and the auxiliary coordinates) and on the spins. Under the interpolating Gibbs measure
with `M + 1` constraints, the product `u'(S_M^{r₁}) u'(S_M^{r₂})` of the last constraint can be
replaced by `r̂(q)`. For Hölder conjugate exponents `p₁, p₂` the error is at most
`K ν_s(|f|^{p₁})^{1/p₁} ν_s(|R_{1,2} - q|^{p₂})^{1/p₂}`.

This is Proposition 2.3.5 (`exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le`) for the system
with `M` constraints and one new field. All spins of the new field have the same weight, therefore
the covariance of the field is a function of the overlap, and the term of order `1 / (N + 1)` of
Eq. (2.62) does not appear. -/
theorem exists_abs_integral_last_constraint_mul_le.{uR} (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {s q r : ℝ}, s ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {r₁ r₂ : R}, r₁ ≠ r₂ →
        ∀ {f₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) →
          (R → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) → ℝ}, Measurable (Function.uncurry f₀) →
        ∀ {C : ℝ}, (∀ ω a, |f₀ ω a| ≤ C) → ∀ {p₁ p₂ : ℝ}, p₁.HolderConjugate p₂ →
        |∫ ω, ∫ σ, (deriv u S[N + 1, s, q](ω, σ r₁, Fin.last M) *
              deriv u S[N + 1, s, q](ω, σ r₂, Fin.last M) - perceptronRhat u q) *
            f₀ ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (fun l => ((σ l).1, Fin.init (σ l).2))
            ∂(Measure.pi fun _ : R => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1]| ≤
          K * ((∫ ω, ∫ σ, |f₀ ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2)
                fun l => ((σ l).1, Fin.init (σ l).2)| ^ p₁
                ∂(Measure.pi fun _ : R => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1]) ^
                  (1 / p₁) *
              (∫ ω, ∫ σ, |((N : ℝ) + 1)⁻¹ *
                  ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ) - q| ^ p₂
                ∂(Measure.pi fun _ : Fin 2 => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1]) ^
                  (1 / p₂)) := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le.{uR, 0, 0, 0, 0, 0} R D
  refine ⟨K, hK0, ?_⟩
  intro N M s q r hs hq u hd hb r₁ r₂ hr f₀ hf₀ C hf₀C p₁ p₂ hp
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hu' : Measurable (deriv u) := measurable_deriv u
  let E (ω : Ω[M, N + 1]) (x : 𝓢[M, N + 1]) : ℝ := E[M, N + 1, u, s, q, r](ω, x)
  have hE : Measurable fun p : Ω[M, N + 1] × 𝓢[M, N + 1] => E p.1 p.2 :=
    measurable_interpEnergy_joint (L := N + 1) (M := M) hu.measurable s q r
  have hEi (ω) := integrable_exp_of_ae_le
    (measurable_interpEnergy_slice (L := N + 1) (M := M) hu.measurable s q r ω).aemeasurable
    (ae_of_all μ[M, N + 1] (interpEnergy_le hu.le s q r ω))
  obtain ⟨hvar, hcov⟩ := interp_field_dotProducts (N := N) hs hq
  let d (τ τ' : Fin (N + 1) → ℤˣ) : ℝ :=
    |((N : ℝ) + 1)⁻¹ * ∑ i, ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ) - q|
  have hR : Measurable fun p : 𝓢[M, N + 1] × 𝓢[M, N + 1] =>
      ((N : ℝ) + 1)⁻¹ * ∑ i, ((p.1.1 i : ℤ) : ℝ) * ((p.2.1 i : ℤ) : ℝ) - q := by fun_prop
  have hd_m : Measurable fun p : 𝓢[M, N + 1] × 𝓢[M, N + 1] => d p.1.1 p.2.1 := hR.norm
  have hf_m : Measurable fun p : Ω[M, N + 1] × (R → 𝓢[M, N + 1]) × (R → ℝ) => f₀ p.1 p.2.1 :=
    hf₀.comp (by fun_prop : Measurable fun p : Ω[M, N + 1] × (R → 𝓢[M, N + 1]) × (R → ℝ) =>
      (p.1, p.2.1))
  have hfp_m : Measurable fun p : Ω[M, N + 1] × (R → 𝓢[M, N + 1]) => |f₀ p.1 p.2| ^ p₁ :=
    hf₀.norm.pow_const p₁
  obtain ⟨hfi, hfi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le
    (P := ℙ[M, N + 1]) (μ := μ[M, N + 1]) (E := E) hE hf₀
    (ae_of_all _ fun ω => ae_of_all _ (hf₀C ω))
  have hpow (ω a) : |(|f₀ ω a| ^ p₁)| = |f₀ ω a| ^ p₁ := abs_of_nonneg (by positivity)
  obtain ⟨hfp, hfp₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le
    (P := ℙ[M, N + 1]) (μ := μ[M, N + 1]) (E := E) hE hfp_m
    (ae_of_all _ fun ω => ae_of_all _ fun a =>
      (hpow ω a).trans_le (Real.rpow_le_rpow (abs_nonneg _) (hf₀C ω a) hp.pos.le))
  simp only [hpow] at hfp₁
  -- the averages with the last constraint are averages with a new field
  have hW := integral_integral_interpolating_succ_eq_new_field (L := N + 1) hu.measurable hu.le
    s q r (Ψ := fun ω a S => f₀ ω a * (deriv u (S r₁) * deriv u (S r₂)))
    (hf_m.mul (by fun_prop))
  have hU := integral_integral_interpolating_succ_eq_new_field (L := N + 1) hu.measurable hu.le
    s q r (Ψ := fun ω a (_ : R → ℝ) => f₀ ω a) hf_m
  have hA := integral_integral_interpolating_succ_eq_new_field (L := N + 1) hu.measurable hu.le
    s q r (Ψ := fun ω a (_ : R → ℝ) => |f₀ ω a| ^ p₁) (hf_m.norm.pow_const p₁)
  have hB := integral_integral_interpolating_succ_eq_new_field (L := N + 1) (M := M) hu.measurable
    hu.le s q r (Ψ := fun _ (a : Fin 2 → 𝓢[M, N + 1]) (_ : Fin 2 → ℝ) =>
      d (a 0).1 (a 1).1 ^ p₂) ((hd_m.comp (by fun_prop : Measurable fun p :
        Ω[M, N + 1] × (Fin 2 → 𝓢[M, N + 1]) × (Fin 2 → ℝ) => (p.2.1 0, p.2.1 1))).pow_const p₂)
  have h := hK ℙ[M, N + 1] μ[M, N + 1] hE hEi (π := Prod.fst) measurable_fst X[N + 1, s, q] b[s, q]
    hq hvar hd hb hf₀ hfi hfi₁ (d := d) (ε := 0) (fun _ _ => abs_nonneg _)
    (fun τ τ' => (hcov τ τ').trans_eq (add_zero _).symm) hr fun i j hij =>
      (integral_integral_pi_tilted_prod_abs_mul_le_holder ℙ[M, N + 1] γ[Fin (N + 1) ⊕ Unit]
        μ[M, N + 1] γ[Unit] hE hEi hf₀
        ((Option.some_injective _).comp (Option.some_injective _)) hij
        (V := fun w x => u (X[N + 1, s, q] x.1.1 ⬝ᵥ w + b[s, q] ⬝ᵥ x.2))
        (hu.measurable.comp (measurable_dotProduct_label_add_dotProduct_label (K_aux := Unit)
          (measurable_fst : Measurable (Prod.fst : 𝓢[M, N + 1] → _)) X[N + 1, s, q]
          fun _ => b[s, q])) (fun _ _ => hu.abs_le _)
        (d := fun x y => d x.1 y.1) hd_m (fun _ _ => abs_nonneg _)
        (fun _ _ => abs_spin_overlap_sub_le_two hq _ _) hp hfp hfp₁).trans_eq
          (congrArg₂ (fun x y => x ^ (1 / p₁) * y ^ (1 / p₂)) hA.symm hB.symm)
  rw [zero_mul, add_zero, ← hW, ← hU] at h
  refine (congrArg abs ?_).trans_le h
  have hSm (l : R) := hu'.comp
    (measurable_interpField_replica_joint (L := N + 1) (M := M + 1) s q (Fin.last M) l)
  exact integral_integral_pi_tilted_sub_const_mul
    (measurable_interpEnergy_joint (L := N + 1) (M := M + 1) hu.measurable s q r)
    ℙ[M + 1, N + 1] ((hSm r₁).mul (hSm r₂)) (hf₀.comp (by simp only [Fin.init_def]; fun_prop :
      Measurable fun p : Ω[M + 1, N + 1] × (R → 𝓢[M + 1, N + 1]) =>
        (((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2), fun l => ((p.2 l).1, Fin.init (p.2 l).2))))
    (fun _ _ => abs_mul_le_sq_of_abs_le (hu.abs_deriv_le_abs _) (hu.abs_deriv_le_abs _))
    (fun _ _ => hf₀C _ _) (perceptronRhat u q)

end LastConstraint

end SpinGlasses

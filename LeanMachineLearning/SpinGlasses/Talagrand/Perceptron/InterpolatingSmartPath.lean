/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPathEndpoints
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPathLastConstraint
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingOverlap
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPathModel
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathCavityBound
import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallBackward
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairAverageTilted
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint

/-!
# The overlap estimate of the `s`-interpolating Hamiltonian (Talagrand Section 2.4, Eq. (2.80))

The `(s, t)`-smart path of `InterpolatingSmartPathModel.lean` joins the `s`-interpolating
Hamiltonian (2.76), at `t = 1`, to a system with a decoupled last spin, at `t = 0`. This file bounds
the derivative along the path and deduces that the overlap concentrates around `q`.

## Main statements

* `exists_hasDerivAt_interpSP_abs_le_holder`: the Hölder bound of the derivative
  (Proposition 2.3.6 along the path);
* `integral_interpSP_fin_two_le_two_mul_interpolating`: at small load, an average at time `t` is at
  most twice the average at time `1`;
* `integral_interpolating_overlap_sub_sq_le`: Eq. (2.80), the bound `L / (N + 1)` of the mean square
  of `R₁₂ - q`, uniformly in `s`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

open scoped InterpolatingNotation

universe uR

/-- The standard Gaussian law on `K → ℝ`. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

/-! ### Bounds of the derivative -/

/-- A function of the spins of the replicas is jointly measurable. -/
private lemma measurable_spin_observable {N M : ℕ} {J : Type uR} [Finite J]
    (b : (J → PerceptronSpin N) → ℝ) :
    Measurable fun p : InterpSPDisorder N M × (J → InterpSPState N M) => b fun k => (p.2 k).1 :=
  (measurable_of_finite b).comp (by fun_prop : Measurable
    fun (p : InterpSPDisorder N M × (J → InterpSPState N M)) (k : J) => (p.2 k).1)

/-- The two pair averages of the derivative along the path, compared through their pair terms. -/
private lemma abs_integral_replicaPairAverage_interpSP_sub_le
    {N M : ℕ} {R : Type uR} [Fintype R] [LinearOrder R]
    {u : ℝ → ℝ} {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂) (s t q r : ℝ) (v : ℝ≥0)
    (f : (R → PerceptronSpin N) → ℝ) (k : Fin M) (c : ℝ) {b : ℝ}
    (hterm : ∀ i j : Option (Option R), i ≠ j →
      |(∫ ω, ∫ τ : Option (Option R) → InterpSPState N M,
          (f (fun l => (τ (some (some l))).1) *
            (((τ i).1.2 : ℤ) : ℝ) * (((τ j).1.2 : ℤ) : ℝ)) *
          (deriv u (interpSPField s t q ω (τ i) k) * deriv u (interpSPField s t q ω (τ j) k))
        ∂(Measure.pi fun _ => μₜ[N, M, u, s, t, q, r](ω)) ∂(interpSPDisorder N M v)) -
      c * interpSPAvg u M s q r v t (fun σ : Option (Option R) → PerceptronSpin N =>
          f (fun l => σ (some (some l))) * (((σ i).2 : ℤ) : ℝ) * (((σ j).2 : ℤ) : ℝ))| ≤ b) :
    |(∫ ω, replicaPairAverage μₜ[N, M, u, s, t, q, r](ω)
          (fun x : R → InterpSPState N M => f (fun l => (x l).1))
          (fun a b => ((a.1.2 : ℤ) : ℝ) * ((b.1.2 : ℤ) : ℝ) *
            deriv u (interpSPField s t q ω a k) * deriv u (interpSPField s t q ω b k))
          ∂(interpSPDisorder N M v)) -
        c * ∫ ω, replicaPairAverage μₜ[N, M, u, s, t, q, r](ω)
          (fun x : R → InterpSPState N M => f (fun l => (x l).1))
          (fun a b => ((a.1.2 : ℤ) : ℝ) * ((b.1.2 : ℤ) : ℝ)) ∂(interpSPDisorder N M v)| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * b := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |f x|
  have hF : Measurable fun x : R → InterpSPState N M => f fun l => (x l).1 :=
    (measurable_of_finite f).comp (by fun_prop)
  have hε : Measurable fun a : InterpSPState N M => ((a.1.2 : ℤ) : ℝ) :=
    measurable_units_cast.comp (measurable_snd.comp measurable_fst)
  have hu' : Measurable fun p : InterpSPDisorder N M × InterpSPState N M =>
      deriv u (interpSPField s t q p.1 p.2 k) :=
    (measurable_deriv u).comp (measurable_interpSPField s t q k)
  have hV : Measurable fun p : InterpSPDisorder N M × (InterpSPState N M × InterpSPState N M) =>
      ((p.2.1.1.2 : ℤ) : ℝ) * ((p.2.2.1.2 : ℤ) : ℝ) :=
    (hε.comp (measurable_fst.comp measurable_snd)).mul
      (hε.comp (measurable_snd.comp measurable_snd))
  have h₁ := hu'.comp (f := fun p : InterpSPDisorder N M × (InterpSPState N M × InterpSPState N M)
    => (p.1, p.2.1)) (by fun_prop)
  have h₂ := hu'.comp (f := fun p : InterpSPDisorder N M × (InterpSPState N M × InterpSPState N M)
    => (p.1, p.2.2)) (by fun_prop)
  have hU := (hV.mul h₁).mul h₂
  refine abs_integral_replicaPairAverage_tilted_sub_const_mul_le
    (measurable_interpSPEnergy hu.measurable s t q r) hF (fun _ => hC _) (K := D * D) hU
    (fun ω a b => ?_) (L := 1) hV (fun _ a b => ?_) c fun i j hij => ?_
  · simp only [abs_mul, abs_unit_intCast, one_mul]
    exact (abs_mul _ _).symm.trans_le
      (abs_mul_le_mul_of_abs_le (hu.abs_deriv_le _) (hu.abs_deriv_le _))
  · rw [abs_mul, abs_unit_intCast, abs_unit_intCast, one_mul]
  · simpa only [mul_assoc, interpSPAvg_def] using hterm i j hij

/-- A bound of the pair terms of the split system bounds the derivative in `t` of `ν_{s,t}(f)`, for
the variance `v = s α r̂`. -/
private lemma exists_hasDerivAt_interpSP_abs_le_of_pair_bound
    {N M : ℕ} {R : Type uR} [Fintype R] [LinearOrder R]
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (q r : ℝ)
    {u : ℝ → ℝ} {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂) {v : ℝ≥0}
    (hv : (v : ℝ) = s * (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q))
    (f : (R → PerceptronSpin N) → ℝ) {K b : ℝ}
    (hterm : ∀ i j : Option (Option R), i ≠ j →
      |(∫ p, ∫ a : Option (Option R) → InterpSPState N M × (Fin 2 → ℝ),
          (f (fun l => (a (some (some l))).1.1) *
            (((a i).1.1.2 : ℤ) : ℝ) * (((a j).1.1.2 : ℤ) : ℝ)) *
            (deriv u Sₛ[N, s, t, q](p.2, (a i).1.1, (a i).2) *
              deriv u Sₛ[N, s, t, q](p.2, (a j).1.1, (a j).2))
          ∂(Measure.pi fun _ => νₛ[N, s, t, q, u, μₜ[N, M, u, s, t, q, r](p.1), Prod.fst](p.2))
          ∂((interpSPDisorder N M v).prod γ[(Fin N ⊕ Unit) ⊕ Unit])) -
        perceptronRhat u q * ∫ p, ∫ a : Option (Option R) → InterpSPState N M × (Fin 2 → ℝ),
          f (fun l => (a (some (some l))).1.1) *
            (((a i).1.1.2 : ℤ) : ℝ) * (((a j).1.1.2 : ℤ) : ℝ)
          ∂(Measure.pi fun _ => νₛ[N, s, t, q, u, μₜ[N, M, u, s, t, q, r](p.1), Prod.fst](p.2))
          ∂((interpSPDisorder N M v).prod γ[(Fin N ⊕ Unit) ⊕ Unit])| ≤ K * b) :
    ∃ d', HasDerivAt (fun t' => interpSPAvg u (M + 1) s q r v t' f) d' t ∧
      |d'| ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) * (2 * (Fintype.card R : ℝ) ^ 2 * K) * b := by
  let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
  have hα0 : 0 ≤ α := by positivity
  refine ⟨_, hasDerivAt_integral_interpSP_ibp hs ht q r v hu f, ?_⟩
  have hpair := abs_integral_replicaPairAverage_interpSP_sub_le hu s t q r v f (Fin.last M)
    (perceptronRhat u q) (b := K * b) fun i j hij => by
      let G (σ : Option (Option R) → PerceptronSpin N) : ℝ :=
        f (fun l => σ (some (some l))) * (((σ i).2 : ℤ) : ℝ) * (((σ j).2 : ℤ) : ℝ)
      have h₁ := integral_pi_interpSP_last_split_spin_mul_field_eq (M := M) hu.measurable
        (fun x => hu.le x) s t q r v G (measurable_deriv u) i j
      have h₂ := integral_pi_interpSP_last_split_spinOnly_eq (M := M) hu.measurable
        (fun x => hu.le x) s t q r v G
      exact (congrArg₂ (fun x y => |x - perceptronRhat u q * y|) h₁ h₂).symm.trans_le
        (hterm i j hij)
  have hsα (x y c rhat : ℝ) (h : |x - rhat * y| ≤ c) :
      |α * s * x - s * (α * rhat) * y| ≤ α * c := by
    have h1 : α * s * x - s * (α * rhat) * y = s * (α * (x - rhat * y)) := by ring
    simp only [h1, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg hα0]
    exact (mul_le_of_le_one_left (mul_nonneg hα0 (abs_nonneg _)) hs.2).trans
      (mul_le_mul_of_nonneg_left h hα0)
  rw [hv]
  exact (hsα _ _ _ _ hpair).trans_eq (by ring)

/-- The observable `f(σ¹, …) ε_i ε_j` of two extra replicas, before the last constraint is split
off: a function `ψ` of its absolute value has the average of `ψ |f|`. -/
private lemma integral_pi_interpSP_last_split_abs_mul_spin_eq
    {N M : ℕ} {R : Type uR} [Fintype R] {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, u x ≤ B) (s t q r : ℝ) (v : ℝ≥0) (f : (R → PerceptronSpin N) → ℝ) (ψ : ℝ → ℝ)
    (i j : Option (Option R)) :
    ∫ p, ∫ a : Option (Option R) → InterpSPState N M × (Fin 2 → ℝ),
        ψ |f (fun l => (a (some (some l))).1.1) * (((a i).1.1.2 : ℤ) : ℝ) *
          (((a j).1.1.2 : ℤ) : ℝ)|
        ∂(Measure.pi fun _ => νₛ[N, s, t, q, u, μₜ[N, M, u, s, t, q, r](p.1), Prod.fst](p.2))
        ∂((interpSPDisorder N M v).prod γ[(Fin N ⊕ Unit) ⊕ Unit]) =
      interpSPAvg u (M + 1) s q r v t fun σ => ψ |f σ| := by
  simp only [abs_mul, abs_unit_intCast, mul_one]
  refine (integral_pi_interpSP_last_split_spinOnly_eq hu hB s t q r v
    fun σ : Option (Option R) → PerceptronSpin N => ψ |f fun l => σ (some (some l))|).trans
    (integral_congr_ae (ae_of_all _ fun ω => ?_))
  have := isProbabilityMeasure_tilted_interpSPEnergy hu hB s t q r ω
  exact integral_pi_comp_injective _ ((Option.some_injective _).comp (Option.some_injective _))
    (fun x : R → InterpSPState N (M + 1) => ψ |f fun l => (x l).1|)
    ((measurable_of_finite fun σ : R → PerceptronSpin N => ψ |f σ|).comp
      (by fun_prop)).aestronglyMeasurable

/-- **`(1, ∞)` derivative bound for `t ↦ ν_{s,t}(f)` (`v = s α r̂`).** -/
private lemma exists_hasDerivAt_interpSP_abs_le_first_moment
    (R : Type uR) [Fintype R] [LinearOrder R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {s t q : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
        q ∈ Icc (0 : ℝ) 1 → ∀ (r : ℝ)
        {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {v : ℝ≥0}, (v : ℝ) = s * (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q) →
        ∀ (f : (R → PerceptronSpin N) → ℝ),
        ∃ d', HasDerivAt (fun t' => interpSPAvg u (M + 1) s q r v t' f) d' t ∧
          |d'| ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) * K *
            ((2 + 1 / (N + 1)) * interpSPAvg u (M + 1) s q r v t fun σ => |f σ|) := by
  obtain ⟨K₂, hK₂0, hK₂⟩ :=
    abs_integral_interp_deriv_mul_sub_rhat_le_first_moment (Option (Option R)) D
  refine ⟨2 * (Fintype.card R : ℝ) ^ 2 * K₂, by positivity, ?_⟩
  intro N M s t q hs ht hq r u hd hb v hv f
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  refine exists_hasDerivAt_interpSP_abs_le_of_pair_bound hs ht q r hu hv f fun i j hij => ?_
  let b (σ : Option (Option R) → PerceptronSpin N) : ℝ :=
    f (fun l => σ (some (some l))) * (((σ i).2 : ℤ) : ℝ) * (((σ j).2 : ℤ) : ℝ)
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |b x|
  have hpair := hK₂ N (interpSPDisorder N M v) (interpSPBase N M)
    (measurable_interpSPEnergy hu.measurable s t q r)
    (integrable_exp_interpSPEnergy hu.measurable (fun x => hu.le x) s t q r)
    Prod.fst measurable_fst hij hs ⟨ht.1.le, ht.2.le⟩ hq hd hb
    (f := fun _ a => b fun k => (a k).1) (measurable_spin_observable b) (M_f := C)
    (fun _ a => hC fun k => (a k).1)
  have h₁ := integral_pi_interpSP_last_split_abs_mul_spin_eq (M := M) hu.measurable
    (fun x => hu.le x) s t q r v f id i j
  simp only [id] at h₁
  rw [h₁] at hpair
  exact hpair

/-- **General Hölder (`p₁.HolderConjugate p₂`) derivative bound for `t ↦ ν_{s,t}(f)`**
(Proposition 2.3.6 along the `(s, t)`-smart path), for the variance `v = s α r̂` of the last field.
The constant `K` depends only on `|R|` and `D` (chosen before `N, M, s, t, q, r, u, f, p₁, p₂`). -/
theorem exists_hasDerivAt_interpSP_abs_le_holder
    (R : Type uR) [Fintype R] [LinearOrder R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {s t q : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
        q ∈ Icc (0 : ℝ) 1 → ∀ (r : ℝ)
        {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {v : ℝ≥0}, (v : ℝ) = s * (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q) →
        ∀ (f : (R → PerceptronSpin N) → ℝ)
        {p₁ p₂ : ℝ}, p₁.HolderConjugate p₂ →
        ∃ d', HasDerivAt (fun t' => interpSPAvg u (M + 1) s q r v t' f) d' t ∧
          |d'| ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) * K *
            (interpSPAvg u (M + 1) s q r v t (fun σ => |f σ| ^ p₁) ^ (1 / p₁) *
              interpSPAvg u (M + 1) s q r v t (fun σ : Fin 2 → PerceptronSpin N =>
                |R₁₂[N](σ 0, σ 1) - q| ^ p₂) ^ (1 / p₂) +
              1 / (N + 1) * interpSPAvg u (M + 1) s q r v t fun σ => |f σ|) := by
  obtain ⟨K₂, hK₂0, hK₂⟩ :=
    abs_integral_interp_deriv_mul_sub_rhat_le_holder (Option (Option R)) D
  refine ⟨2 * (Fintype.card R : ℝ) ^ 2 * K₂, by positivity, ?_⟩
  intro N M s t q hs ht hq r u hd hb v hv f p₁ p₂ hp
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  refine exists_hasDerivAt_interpSP_abs_le_of_pair_bound hs ht q r hu hv f fun i j hij => ?_
  let b (σ : Option (Option R) → PerceptronSpin N) : ℝ :=
    f (fun l => σ (some (some l))) * (((σ i).2 : ℤ) : ℝ) * (((σ j).2 : ℤ) : ℝ)
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |b x|
  have hpair := hK₂ N (interpSPDisorder N M v) (interpSPBase N M)
    (measurable_interpSPEnergy hu.measurable s t q r)
    (integrable_exp_interpSPEnergy hu.measurable (fun x => hu.le x) s t q r)
    Prod.fst measurable_fst hij hs ⟨ht.1.le, ht.2.le⟩ hq hd hb
    (f := fun _ a => b fun k => (a k).1) (measurable_spin_observable b) (M_f := C)
    (fun _ a => hC fun k => (a k).1) hp
  have h₁ := integral_pi_interpSP_last_split_abs_mul_spin_eq (M := M) hu.measurable
    (fun x => hu.le x) s t q r v f id i j
  have h₂ := integral_pi_interpSP_last_split_abs_mul_spin_eq (M := M) hu.measurable
    (fun x => hu.le x) s t q r v f (· ^ p₁) i j
  have h₃ := integral_pi_interpSP_last_split_spinOnly_eq (M := M) hu.measurable
    (fun x => hu.le x) s t q r v
    fun σ : Fin 2 → PerceptronSpin N => |R₁₂[N](σ 0, σ 1) - q| ^ p₂
  simp only [id] at h₁
  rw [h₁, h₂, h₃] at hpair
  exact hpair

/-! ### The overlap along the path -/

/-- The overlap of two configurations of `N + 1` spins, with the last spin written separately. -/
private lemma overlap_snoc_eq {N : ℕ} (a b : PerceptronSpin N) :
    ((N : ℝ) + 1)⁻¹ * ∑ i : Fin (N + 1),
        (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) a.1 a.2) i : ℤ) : ℝ) *
          (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) b.1 b.2) i : ℤ) : ℝ) = R₁₂[N](a, b) := by
  rw [Fin.sum_univ_castSucc, div_eq_inv_mul]
  simp

/-- At `t = 1`, the average of `(ε₁ ε₂ - q) (R₁₂ - q)` is the mean square of `R₁₂ - q` under the
`s`-interpolating Hamiltonian, because all spins have the same role. -/
private lemma interpSPAvg_one_last_spin_mul_overlap_eq {N M : ℕ}
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B) (s q r : ℝ) (v : ℝ≥0) :
    interpSPAvg u M s q r v 1 (fun σ : Fin 2 → PerceptronSpin N =>
        ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ) - q) * (R₁₂[N](σ 0, σ 1) - q)) =
      interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q) ^ 2) := by
  have h := interpSPAvg_one (N := N) (M := M) hu s q r v fun σ : Fin 2 → Fin (N + 1) → ℤˣ =>
    (((σ 0 (Fin.last N) : ℤ) : ℝ) * ((σ 1 (Fin.last N) : ℤ) : ℝ) - q) *
      (((N : ℝ) + 1)⁻¹ * ∑ i, ((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q)
  simp only [Fin.snoc_last, overlap_snoc_eq] at h
  have hsym := integral_interpolating_overlap_mul_eq_last_site (N := N) (M := M) hu hB s q r id
  simp only [id_eq, ← sq] at hsym
  exact h.trans hsym.symm

/-- Without constraints and for `q = r = 0` the mean square of the overlap is `1 / (N + 1)`. -/
private lemma interpFieldAvg_overlap_sq_zero_constraints
    (N : ℕ) {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    interpFieldAvg u 0 s 0 0 (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - 0) ^ 2) =
      1 / ((N : ℝ) + 1) := by
  have hae : ∀ᵐ ω ∂interpSPDisorder N 0 0, ω.2.2.1 = 0 := by
    have hy : ∀ᵐ y : ℝ ∂gaussianReal 0 (0 : ℝ≥0), y = 0 := by
      rw [gaussianReal_zero_var]
      exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    rw [interpSPDisorder_def]
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hy))
  have h0 := integral_interpSP_zero_last_spin_eq (N := N) (M := 0) hu hB hs (hr0 := le_rfl)
    (q := 0) (by simp)
  rw [mul_zero, Real.toNNReal_zero] at h0
  refine (interpSPAvg_one_last_spin_mul_overlap_eq hu hB s 0 0 0).symm.trans
    ((integral_congr_ae (hae.mono fun ω hω => ?_)).trans (h0.trans (by norm_num)))
  have hE : interpSPEnergy u s 1 0 0 ω = interpSPEnergy u s 0 0 0 ω := by
    funext x
    simp [interpSPEnergy_def, hω]
  simp only [hE]

/-- For `f = (ε₁ ε₂ - q) (R₁₂ - q)`, the two terms of the Hölder bound with exponents `2` and `2`
are at most `2 𝔼 (R₁₂ - q)²` and `4 / (N + 1)`. -/
private lemma rpow_integral_last_spin_mul_overlap_le {N : ℕ}
    (ν : Measure (Fin 2 → PerceptronSpin N)) [IsProbabilityMeasure ν] {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) :
    (∫ a, |((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) * (R₁₂[N](a 0, a 1) - q)| ^ (2 : ℝ)
          ∂ν) ^ (1 / (2 : ℝ)) *
        (∫ a, |R₁₂[N](a 0, a 1) - q| ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) +
        1 / (N + 1) *
          ∫ a, |((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) * (R₁₂[N](a 0, a 1) - q)| ∂ν ≤
      2 * ∫ a, (R₁₂[N](a 0, a 1) - q) ^ 2 ∂ν + 4 / (N + 1) := by
  let R (a : Fin 2 → PerceptronSpin N) : ℝ := R₁₂[N](a 0, a 1)
  let f (a : Fin 2 → PerceptronSpin N) : ℝ :=
    ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) * (R a - q)
  have hε (a : Fin 2 → PerceptronSpin N) :
      |(((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q| ≤ 2 :=
    Int.abs_units_cast_mul_sub_le_two (a 0).2 (a 1).2 hq
  have hf (a : Fin 2 → PerceptronSpin N) : |f a| ≤ 2 * |R a - q| :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hε a) (abs_nonneg _))
  have hf4 (a : Fin 2 → PerceptronSpin N) : |f a| ≤ 4 := by
    have : |R a - q| ≤ 2 := abs_perceptron_overlap_sub_le_two hq _ _
    linarith [hf a]
  have hsq : ∫ a, |f a| ^ (2 : ℝ) ∂ν ≤ 2 ^ 2 * ∫ a, (R a - q) ^ 2 ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono .of_finite .of_finite fun a => ?_
    simp only [Real.rpow_two]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hf a) 2).trans_eq (by rw [mul_pow, sq_abs])
  have h4 : ∫ a, |f a| ∂ν ≤ 4 :=
    (integral_mono .of_finite .of_finite hf4).trans_eq (by simp)
  have hI : 0 ≤ ∫ a, (R a - q) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hsq ⊢
  refine add_le_add ?_ ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring))
  calc _ ≤ √(2 ^ 2 * ∫ a, (R a - q) ^ 2 ∂ν) * √(∫ a, (R a - q) ^ 2 ∂ν) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
    _ = 2 * ∫ a, (R a - q) ^ 2 ∂ν := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, mul_assoc,
          Real.mul_self_sqrt hI]

/-- The derivative in `t` of the average of `(ε₁ ε₂ - q) (R₁₂ - q)` is bounded by the mean square
of `R₁₂ - q` at the same time `t`. -/
private lemma exists_hasDerivAt_interpSP_last_spin_mul_overlap_abs_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {s t q : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
        q ∈ Icc (0 : ℝ) 1 → ∀ (r : ℝ)
        {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {v : ℝ≥0}, (v : ℝ) = s * (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q) →
        ∃ d', HasDerivAt (fun t' => interpSPAvg u (M + 1) s q r v t'
            fun σ : Fin 2 → PerceptronSpin N =>
              ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ) - q) * (R₁₂[N](σ 0, σ 1) - q)) d' t ∧
          |d'| ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) * K *
            (2 * interpSPAvg u (M + 1) s q r v t (fun σ : Fin 2 → PerceptronSpin N =>
              (R₁₂[N](σ 0, σ 1) - q) ^ 2) + 4 / (N + 1)) := by
  obtain ⟨K, hK0, hK⟩ := exists_hasDerivAt_interpSP_abs_le_holder (Fin 2) D
  refine ⟨K, hK0, fun N M s t q hs ht hq r u hd hb v hv => ?_⟩
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨d', hd', hbd⟩ := hK N M hs ht hq r hd hb hv _ Real.HolderConjugate.two_two
  refine ⟨d', hd', hbd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  obtain ⟨ν, _, hν⟩ := exists_isProbabilityMeasure_interpSPAvg_eq (N := N) (M := M + 1)
    (R := Fin 2) hu.measurable (fun x => hu.le x) s t q r v
  simp only [hν]
  exact rpow_integral_last_spin_mul_overlap_le ν hq

/-- A load `α` with `α K ≤ log 2` gives a growth factor at most `2` on `[0, 1]`. -/
private lemma exp_mul_one_sub_le_two {a t : ℝ} (ha : a ≤ Real.log 2) (ha0 : 0 ≤ a)
    (ht : t ∈ Icc (0 : ℝ) 1) : Real.exp (a * (1 - t)) ≤ 2 := by
  calc Real.exp (a * (1 - t)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2
        ((mul_le_of_le_one_right ha0 (by linarith [ht.1])).trans ha)
    _ = 2 := Real.exp_log zero_lt_two

/-- **Uniform domination `ν_{s,t}(F) ≤ 2 ν_s(F)` along `t ∈ [0, 1]` at small load,** for the
variance `v = s α r̂` of the last field. -/
theorem integral_interpSP_fin_two_le_two_mul_interpolating (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {s t q : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        q ∈ Icc (0 : ℝ) 1 → ∀ (r : ℝ)
        {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ((M : ℝ) + 1) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {v : ℝ≥0}, (v : ℝ) = s * (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q) →
        ∀ (F : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ), (∀ σ, 0 ≤ F σ) →
        interpSPAvg u (M + 1) s q r v t
            (fun a => F fun l => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (a l).1 (a l).2) ≤
          2 * interpFieldAvg u (M + 1) s q r F := by
  obtain ⟨K₀, hK₀, hderiv⟩ := exists_hasDerivAt_interpSP_abs_le_first_moment (Fin 2) D
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨3 * K₀ / Real.log 2, by positivity, ?_⟩
  intro N M s t q hs ht hq r u hd hb hα v hv F hF0
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  rw [mul_div_assoc', div_le_one hlog2] at hα
  let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
  have hα0 : 0 ≤ α := by positivity
  let f (a : Fin 2 → PerceptronSpin N) : ℝ :=
    F (fun l => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (a l).1 (a l).2)
  let g (t' : ℝ) : ℝ := interpSPAvg u (M + 1) s q r v t' f
  have hg (t' : ℝ) : 0 ≤ g t' := interpSPAvg_nonneg u s q r v t' fun _ => hF0 _
  have hg' (t' : ℝ) (ht' : t' ∈ Ioo (0 : ℝ) 1) :
      ∃ d, HasDerivAt g d t' ∧ -(α * (3 * K₀) * g t') ≤ d := by
    obtain ⟨d, hd', hbd⟩ := hderiv N M hs ht' hq r hd hb hv f
    simp only [f, abs_of_nonneg (hF0 _)] at hbd
    refine ⟨d, hd', neg_le_of_abs_le (hbd.trans ?_)⟩
    have h1N : 1 / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    calc α * K₀ * ((2 + 1 / (N + 1)) * g t') ≤ α * K₀ * (3 * g t') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (hg t'))
            (by positivity)
      _ = α * (3 * K₀) * g t' := by ring
  have hle : g t ≤ 2 * g 1 :=
    (le_exp_mul_endpoint_of_exists_hasDerivAt
      (continuousOn_interpSPAvg hu.continuous hu.abs_le s q r v f) hg' ht).trans
      (mul_le_mul_of_nonneg_right (exp_mul_one_sub_le_two hα (by positivity) ht) (hg 1))
  exact hle.trans_eq (congrArg _ (interpSPAvg_one hu.measurable s q r v F))

/-- If `Q` differs from `(1 - q²) / n` by at most `α K (4 Q + 4 / n)` with `8 α K ≤ 1`, then
`Q ≤ 3 / n`. -/
private lemma le_three_div_of_abs_sub_le {Q q α K n : ℝ} (hn : 0 < n) (hQ : 0 ≤ Q)
    (ha : α * (8 * K) ≤ 1) (h : |Q - (1 - q ^ 2) / n| ≤ α * K * (2 * (2 * Q) + 4 / n)) :
    Q ≤ 3 / n := by
  have h1 : (1 - q ^ 2) / n ≤ 1 / n :=
    div_le_div_of_nonneg_right (by linarith [sq_nonneg q]) hn.le
  have h2 : α * K * (2 * (2 * Q) + 4 / n) ≤ 1 / 8 * (2 * (2 * Q) + 4 / n) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : 4 / n = 4 * (1 / n) := by ring
  have h4 : 3 / n = 3 * (1 / n) := by ring
  rw [h4]
  rw [h3] at h h2
  linarith [(abs_le.1 h).2]

/-- **Talagrand Section 2.4, Eq. (2.80): uniform overlap concentration along the `s`-interpolating
Hamiltonian (2.76).**
Given `D ∈ ℝ`, there exist constants `K(D) ≥ 0` and `L ≥ 0` (chosen before `N, M, s, u, q, r`)
such that whenever `u` satisfies (2.7), `α = M / (N + 1)` satisfies `α * K(D) ≤ 1`, `(q, r)` solves
the replica-symmetric system (2.68) for load `α`, and `s ∈ [0, 1]`, the two-replica overlap under
the `s`-interpolating Gibbs measure satisfies `ν_s((R_{1,2} - q)²) ≤ L / (N + 1)` for every
`N, M : ℕ` (including `M = 0` and `N = 0`). -/
theorem integral_interpolating_overlap_sub_sq_le (D : ℝ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
            (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q) ^ 2) ≤
          L / ((N : ℝ) + 1) := by
  obtain ⟨K₁, hK₁, hder⟩ := exists_hasDerivAt_interpSP_last_spin_mul_overlap_abs_le D
  obtain ⟨K₂, hK₂, hdom⟩ := integral_interpSP_fin_two_le_two_mul_interpolating D
  refine ⟨max K₂ (8 * K₁), 3, le_max_of_le_left hK₂, by norm_num, ?_⟩
  intro N M s hs u hd hb hα q r hq hr
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := hq ▸ integral_tanh_sq_sqrt_mem_Icc r
  rcases M with _ | M
  · obtain rfl : r = 0 := by simp [hr]
    obtain rfl : q = 0 := by simp [hq]
    exact (interpFieldAvg_overlap_sq_zero_constraints N hu.measurable (fun x => hu.le x)
      hs).trans_le (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  push_cast at hα hr
  have hα0 : 0 ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg hα0 (perceptronRhat_nonneg u q)
  have hv : ((s * r).toNNReal : ℝ) = s * (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q) := by
    rw [Real.coe_toNNReal _ (mul_nonneg hs.1 hr0), ← hr]
  have hα₁ := (mul_le_mul_of_nonneg_left (le_max_left K₂ (8 * K₁)) hα0).trans hα
  have hα₂ := (mul_le_mul_of_nonneg_left (le_max_right K₂ (8 * K₁)) hα0).trans hα
  have hdom' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hdom N M hs ht hq_mem r hd hb hα₁ hv
    (fun σ => (((N : ℝ) + 1)⁻¹ * ∑ i, ((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q) ^ 2)
    fun _ => sq_nonneg _
  simp only [overlap_snoc_eq] at hdom'
  have hinc := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo
    (continuousOn_interpSPAvg (N := N) (M := M + 1) (R := Fin 2) hu.continuous hu.abs_le
      s q r (s * r).toNNReal fun σ =>
        ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ) - q) * (R₁₂[N](σ 0, σ 1) - q))
    (fun t ht => by
      obtain ⟨d', hd', hbd⟩ := hder N M hs ht hq_mem r hd hb hv
      exact ⟨d', hd', hbd.trans (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (hdom' t ⟨ht.1.le, ht.2.le⟩) zero_le_two) _)
        (mul_nonneg hα0 hK₁))⟩)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [interpSPAvg_one_last_spin_mul_overlap_eq hu.measurable (fun x => hu.le x),
    integral_interpSP_zero_last_spin_eq hu.measurable (fun x => hu.le x) hs hr0 hq] at hinc
  exact le_three_div_of_abs_sub_le (by positivity)
    (interpFieldAvg_nonneg u s q r fun _ => sq_nonneg _) hα₂
    (by simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hinc)

end SpinGlasses

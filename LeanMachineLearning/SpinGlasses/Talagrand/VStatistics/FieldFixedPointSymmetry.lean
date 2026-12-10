/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CenteredFieldSum
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel

/-!
# Symmetry between the active constraints in the proof of Theorem 5.4.3

Talagrand, *Spin Glasses* Vol. I, Section 5.4, the beginning of the proof of Theorem 5.4.3,
(5.51)--(5.53). For the set `K` of active constraints, the empirical field is
`A(y) = N⁻¹ ∑_{k ∈ K} u(S_k, y) - γ(y)` (5.51). The constraints in `K` are exchangeable, so
`E⟨A(y)²⟩ = E⟨(α u(S_{k₀}, y) - γ(y)) A(y)⟩` for each `k₀ ∈ K`; removing the constraint `k₀` from
`A` costs at most `N⁻¹ D` (5.52), which gives (5.53).

* `SpinGlasses.PairPotential.measurable_uncurry`: the two-body potential is measurable;
* `SpinGlasses.measurable_empiricalField`, `SpinGlasses.abs_empiricalField_le`: `A(y)` is
  measurable and `|A(y)| ≤ 2 α D`;
* `SpinGlasses.integral_integral_tilted_sq_le`: a bounded observable has second moment `≤ C²`;
* `SpinGlasses.integral_integral_tilted_sq_sum_eq`: the symmetry step, in a general form;
* `SpinGlasses.sq_empiricalField_le_cavity_term`: (5.53).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

open scoped SpinGlasses.FieldEnergyNotation

section Model

variable {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}

/-- The two-body potential of a `PairPotential` is measurable (it is differentiable). -/
theorem PairPotential.measurable_uncurry (hu : PairPotential u w w₁ D) :
    Measurable (uncurry u) :=
  (continuous_iff_continuousAt.2 fun p => (hu.hasFDerivAt p.1 p.2).continuousAt).measurable

/-! ### Elementary bounds -/

/-- `|A(y)| ≤ 2 α D` for the empirical field `A` of (5.51), summed over any finite set `J` of
constraints with `c |J| ≤ α`, when `|u| ≤ D` and `|γ| ≤ α D`. -/
theorem abs_empiricalField_le {ι : Type*} (hu : ∀ x y, |u x y| ≤ D) {c α : ℝ} (hc : 0 ≤ c)
    {J : Finset ι} (hα : c * J.card ≤ α) {γ : ℝ → ℝ} (hγb : ∀ y, |γ y| ≤ α * D) (S : ι → ℝ)
    (y : ℝ) : |Aemp[c, u, γ, J, y, S]| ≤ 2 * (α * D) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have h1 : |c * ∑ k ∈ J, u (S k) y| ≤ α * D := by
    rw [abs_mul, abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul _ _ D fun k _ => hu _ _)) hc).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hα hD
  exact (abs_sub _ _).trans (by linarith [hγb y])

/-- The empirical field `A(y)` of (5.51) is jointly measurable in the disorder and the state. -/
theorem measurable_empiricalField (hu : Measurable (uncurry u)) (c : ℝ) (γ : ℝ → ℝ) (y t : ℝ)
    (J : Finset (Fin M)) : Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      Aemp[c, u, γ, J, y, smartPathField t p.1 p.2] :=
  ((Finset.measurable_sum J fun k _ => hu.comp ((measurable_smartPathField t k).prodMk
    measurable_const)).const_mul c).sub_const (γ y)

/-- A bounded observable has second moment at most the square of its bound, for any energy
bounded above (so that every Gibbs law is a probability measure) and any probability disorder. -/
theorem integral_integral_tilted_sq_le {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P]
    {F : SmartPathDisorder N M → SmartPathState N M → ℝ} {C : ℝ} (hC : ∀ ω x, |F ω x| ≤ C)
    (t : ℝ) : 0 ≤ 𝔼⟨F ω x ^ 2⟩[ω, x; V, t, P] ∧ 𝔼⟨F ω x ^ 2⟩[ω, x; V, t, P] ≤ C ^ 2 := by
  have := fun ω => isProbabilityMeasure_tilted_smartPathFieldEnergy
    (μ := smartPathBase N M) hVm hB ω t
  exact integral_integral_sq_le_of_abs_le hC

/-! ### (a) Symmetry between the active constraints, (5.53) -/

/-- **The symmetry step of (5.53), general form.** For a field energy `V` invariant under the
permutations of the field vector that stabilize `K`, an exchangeable law of the old rows and any
bounded measurable `f`,
`E⟨(c ∑_{k∈K} f(S_k) - g)²⟩ = E⟨(c |K| f(S_{k₀}) - g)(c ∑_{k∈K} f(S_k) - g)⟩` for every `k₀ ∈ K`. -/
theorem integral_integral_tilted_sq_sum_eq {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) {K : Finset (Fin M)}
    (hV : ∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → ∀ S, V (S ∘ π) = V S)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (hPold : ∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) →
      Pold.map (fun g l => g (π l)) = Pold)
    (v : ℝ≥0) {f : ℝ → ℝ} (hfm : Measurable f) {C : ℝ} (hfb : ∀ z, |f z| ≤ C) (c g : ℝ)
    {k₀ : Fin M} (hk₀ : k₀ ∈ K) (t : ℝ) :
    𝔼⟨(c * ∑ k ∈ K, f (smartPathField t ω x k) - g) ^ 2⟩[ω, x; V, t, smartPathDisorder Pold v] =
      𝔼⟨(c * K.card * f (smartPathField t ω x k₀) - g) *
        (c * ∑ k ∈ K, f (smartPathField t ω x k) - g)⟩[ω, x; V, t, smartPathDisorder Pold v] := by
  have : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  refine integral_integral_tilted_sq_sum_eq_of_perm (measurable_smartPathFieldEnergy hVm t)
    (fun ω => isProbabilityMeasure_tilted_smartPathFieldEnergy hVm hB ω t) hk₀
    (F := fun k ω x => f (smartPathField t ω x k))
    (fun k _ => hfm.comp (measurable_smartPathField t k)) (fun k _ ω x => hfb _) c g ?_
  intro π hπ
  exact ⟨smartPathDisorderPerm π, smartPathStatePerm π,
    measurePreserving_smartPathDisorderPerm v π (hPold π hπ),
    measurePreserving_smartPathStatePerm π,
    smartPathFieldEnergy_perm (V := V) π (fun S => hV π hπ S) t,
    fun j _ ω x => congrArg f (smartPathField_perm t π ω x j)⟩

/-- **(5.53).** `E⟨A(y)²⟩_{t,~} ≤ E⟨(α u(S_{k₀}, y) - γ(y)) A_*(y)⟩_{t,~} + 2 αD · cD`, where `A_*`
omits the constraint `k₀` (so `|A - A_*| ≤ cD`, (5.52)). Book hypotheses used: exchangeable rows
and `|u| ≤ D`; the symmetry of `u` is not needed here. -/
theorem sq_empiricalField_le_cavity_term (hu : PairPotential u w w₁ D) {K : Finset (Fin M)}
    {k₀ : Fin M} (hk₀ : k₀ ∈ K) {Pold : Measure (Fin M → Fin N → ℝ)}
    [IsProbabilityMeasure Pold]
    (hPold : ∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) →
      Pold.map (fun g l => g (π l)) = Pold)
    (v : ℝ≥0) {c α : ℝ} (hc : c = 1 / ((N : ℝ) + 1)) (hα : α = c * K.card) {γ : ℝ → ℝ}
    (hγb : ∀ y, |γ y| ≤ α * D) (t y : ℝ) :
    𝔼⟨Aemp[c, u, γ, K, y, smartPathField t ω x] ^ 2⟩[ω, x; VK[c, u, K], t,
        smartPathDisorder Pold v] ≤
      𝔼⟨(α * u (smartPathField t ω x k₀) y - γ y) *
        Aemp[c, u, γ, K.erase k₀, y, smartPathField t ω x]⟩[ω, x; VK[c, u, K], t,
          smartPathDisorder Pold v] + 2 * (α * D) * (c * D) := by
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hP : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  have hV := hu.toFieldOn (M := M) c K
  have hVm : Measurable (VK[c, u, K] : (Fin M → ℝ) → ℝ) := hV.measurable
  have hB : ∀ S : Fin M → ℝ, (VK[c, u, K] : (Fin M → ℝ) → ℝ) S ≤ |c| * (K.card : ℝ) ^ 2 * D / 2 :=
    fun S => hV.le S
  have hfm : Measurable fun z => u z y :=
    hu.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
  have ha := integral_integral_tilted_sq_sum_eq hVm hB
    (fun π hπ S => pairFieldSum_comp_perm c u π hπ S) hPold v hfm (fun z => hu.abs_le z y) c (γ y)
    hk₀ t
  rw [← hα] at ha
  refine ha.trans_le ?_
  have hprob : ∀ ω, IsProbabilityMeasure
      ((smartPathBase N M).tilted (smartPathFieldEnergy (VK[c, u, K]) t ω)) := fun ω =>
    isProbabilityMeasure_tilted_smartPathFieldEnergy hVm hB ω t
  have hEm := measurable_smartPathFieldEnergy (N := N) hVm t
  have hS (k : Fin M) : Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      u (smartPathField t p.1 p.2 k) y := hfm.comp (measurable_smartPathField t k)
  have hF0 : Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      α * u (smartPathField t p.1 p.2 k₀) y - γ y := ((hS k₀).const_mul α).sub_const (γ y)
  have hF0b : ∀ (ω : SmartPathDisorder N M) (x : SmartPathState N M),
      |α * u (smartPathField t ω x k₀) y - γ y| ≤ 2 * (α * D) := fun ω x => by
    refine (abs_sub _ _).trans ?_
    have : |α * u (smartPathField t ω x k₀) y| ≤ α * D := by
      rw [abs_mul, abs_of_nonneg hα0]
      exact mul_le_mul_of_nonneg_left (hu.abs_le _ _) hα0
    linarith [hγb y]
  simpa only [abs_of_nonneg hc0] using
    integral_integral_tilted_mul_sum_le_erase (P := smartPathDisorder Pold v) hEm hprob hk₀
      (F := fun k ω x => u (smartPathField t ω x k) y)
      (U := fun ω x => α * u (smartPathField t ω x k₀) y - γ y)
      (fun k _ => hS k) (fun _ _ ω x => hu.abs_le _ _) hF0 hF0b c (γ y)

end Model

end SpinGlasses

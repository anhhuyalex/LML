/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CenteredFieldSum
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel

/-!
# Symmetry between the active constraints in the proof of Theorem 5.4.3

Talagrand, *Spin Glasses* Vol. I, Section 5.4, the beginning of the proof of Theorem 5.4.3,
(5.51)--(5.53), for the extended deleted system: the fields are `Y_k = cos φ S_{k,t} + sin φ θ_k`
with the background angle `φ`, the state carries the Gaussian layer `ξ̂`, and the spin law is any
finite nonzero measure `ρ` (`cavityFieldVecBg`, `cavityFieldEnergyBg` of `InterpCavityPath`; for
`φ = 0` and `ρ` the counting measure the fields are the smart-path fields). For the set `K` of
active constraints, the empirical field is `A(y) = N⁻¹ ∑_{k ∈ K} u(Y_k, y) - γ(y)` (5.51). The
constraints in `K` are exchangeable, jointly in the old rows `g_k`, the couplings `a_k`, the
variables `z_k` and the layers `ξ_k`, `ξ̂_k`, so
`E⟨A(y)²⟩ = E⟨(α u(Y_{k₀}, y) - γ(y)) A(y)⟩` for each `k₀ ∈ K`; removing the constraint `k₀` from
`A` costs at most `N⁻¹ D` (5.52), which gives (5.53).

* `SpinGlasses.measurable_empiricalField`, `SpinGlasses.abs_empiricalField_le`: `A(y)` is
  measurable and `|A(y)| ≤ 2 α D`;
* `SpinGlasses.cavityFieldVecBg_perm`, `SpinGlasses.cavityFieldEnergyBg_perm`: the transformation
  rules of the extended cavity under a permutation of the constraints;
* `SpinGlasses.integral_integral_sq_empiricalFieldBg_eq`: the exchange of the active constraints;
* `SpinGlasses.sq_empiricalField_le_cavity_term`: (5.53), for the extended system.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

open scoped SpinGlasses.FieldEnergyNotation

section Model

variable {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}

/-! ### Elementary bounds -/

/-- `|A(y)| ≤ 2 α D` for the empirical field `A` of (5.51), summed over any finite set `J` of
constraints with `c |J| ≤ α`, when `|u| ≤ D` and `|γ| ≤ α D`. -/
theorem abs_empiricalField_le {ι : Type*} (hu : ∀ x y, |u x y| ≤ D) {c α : ℝ} (hc : 0 ≤ c)
    {J : Finset ι} (hα : c * J.card ≤ α) {γ : ℝ → ℝ} (hγb : ∀ y, |γ y| ≤ α * D) (S : ι → ℝ)
    (y : ℝ) : |Aemp[c, u, γ, J, y, S]| ≤ 2 * (α * D) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have h1 : |c * ∑ k ∈ J, u (S k) y| ≤ α * D :=
    (abs_mul_sum_le_mul_card_mul_of_abs_le hc J _ fun k _ => hu _ y).trans
      (mul_le_mul_of_nonneg_right hα hD)
  exact (abs_sub _ _).trans (by linarith [hγb y])

/-- The empirical field `A(y)` of (5.51) of the extended cavity fields
`cavityFieldVecBg J t q φ ψ` is jointly measurable in the quenched variable `(ω, z)` and the
extended state `(x, ξ̂)`. -/
theorem measurable_empiricalField (hu : Measurable (uncurry u)) (c : ℝ) (γ : ℝ → ℝ) (y : ℝ)
    (J' J : Finset (Fin M)) (t q φ ψ : ℝ) :
    Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) =>
      Aemp[c, u, γ, J', y, cavityFieldVecBg J t q φ ψ r.1.1 r.1.2 r.2] :=
  ((Finset.measurable_sum J' fun k _ => hu.comp
    (((measurable_pi_apply k).comp (measurable_cavityFieldVecBg J t q φ ψ)).prodMk
      measurable_const)).const_mul c).sub_const (γ y)

/-! ### The action of a permutation of the constraints on the extended cavity -/

/-- **The field of the permuted constraints is the permuted field.** Permuting the disorder, the
variables `z`, the state and the layer `ξ̂` by `π` permutes the fields of the extended cavity
without removed constraints. -/
theorem cavityFieldVecBg_perm (t q φ : ℝ) (π : Equiv.Perm (Fin M)) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M) (ξ : Fin M → ℝ) (k : Fin M) :
    cavityFieldVecBg ∅ t q φ φ (smartPathDisorderPerm π ω) (fun l => z (π l))
        (smartPathStatePerm π x, fun l => ξ (π l)) k =
      cavityFieldVecBg ∅ t q φ φ ω z (x, ξ) (π k) := by
  simp only [cavityFieldVecBg_def, ite_self, smartPathField_perm]

/-- A field energy invariant under permutations of its argument gives an extended cavity energy
invariant under the simultaneous permutation of the disorder, the variables `z`, the state and
the layer `ξ̂`. -/
theorem cavityFieldEnergyBg_perm {V : (Fin M → ℝ) → ℝ} (π : Equiv.Perm (Fin M))
    (hV : ∀ S, V (S ∘ π) = V S) (t q φ : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M) (ξ : Fin M → ℝ) :
    cavityFieldEnergyBg V ∅ t q φ φ (smartPathDisorderPerm π ω) (fun l => z (π l))
        (smartPathStatePerm π x, fun l => ξ (π l)) =
      cavityFieldEnergyBg V ∅ t q φ φ ω z (x, ξ) := by
  rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def]
  have h1 : V (cavityFieldVecBg ∅ t q φ φ (smartPathDisorderPerm π ω) (fun l => z (π l))
      (smartPathStatePerm π x, fun l => ξ (π l))) =
      V (cavityFieldVecBg ∅ t q φ φ ω z (x, ξ)) := by
    rw [← hV (cavityFieldVecBg ∅ t q φ φ ω z (x, ξ))]
    exact congrArg V (funext fun k => cavityFieldVecBg_perm t q φ π ω z x ξ k)
  rw [h1]
  rfl

/-! ### (a) Symmetry between the active constraints, (5.53) -/

/-- **(5.53), the exchange of the active constraints.** For the extended deleted system the
constraints in `K` are exchangeable, so in one factor of `A(y)²` every term `u(Y_k, y)` can be
replaced by `u(Y_{k₀}, y)`: `E⟨A(y)²⟩ = E⟨(c |K| u(Y_{k₀}, y) - γ(y)) A(y)⟩` for `k₀ ∈ K`. -/
theorem integral_integral_sq_empiricalFieldBg_eq (hu : PairPotential u w w₁ D)
    {K : Finset (Fin M)} {k₀ : Fin M} (hk₀ : k₀ ∈ K) {Pold : Measure (Fin M → Fin N → ℝ)}
    [IsProbabilityMeasure Pold]
    (hPold : ∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) →
      Pold.map (fun g l => g (π l)) = Pold)
    (v : ℝ≥0) (c : ℝ) (γ : ℝ → ℝ) {ρ : Measure (PerceptronSpin N)}
    (t q φ y : ℝ) :
    𝔼Bg⟨Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ, VK[c, u, K], ∅,
        t, q, φ, φ,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼Bg⟨(c * K.card * u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k₀) y - γ y) *
          Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
        VK[c, u, K], ∅, t, q, φ, φ,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := by
  have hVm : Measurable (VK[c, u, K] : (Fin M → ℝ) → ℝ) := (hu.toFieldOn (M := M) c K).measurable
  have hfm : Measurable fun z => u z y := hu.measurable_fst y
  have hEm := measurable_cavityFieldEnergyBg (N := N) hVm ∅ t q φ φ
  have hY (k : Fin M) : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => cavityFieldVecBg ∅ t q φ φ r.1.1 r.1.2 r.2 k :=
    (measurable_pi_apply k).comp (measurable_cavityFieldVecBg ∅ t q φ φ)
  have hS (k : Fin M) : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) =>
      u (cavityFieldVecBg ∅ t q φ φ r.1.1 r.1.2 r.2 k) y := hfm.comp (hY k)
  exact integral_integral_tilted_sq_sum_eq_of_perm (P := (smartPathDisorder Pold v).prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun p a => cavityFieldEnergyBg (VK[c, u, K]) ∅ t q φ φ p.1 p.2 a) hEm hk₀
    (F := fun k p a => u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k) y) (fun k _ => hS k)
    (fun k _ p a => hu.abs_le _ _) c (γ y) (fun π hπ => by
      obtain ⟨cz, hcz, hczm⟩ := exists_measurePreserving_comp_perm_pi (gaussianReal 0 1) π
      have hbase : MeasurePreserving (smartPathStatePerm (N := N) (M := M) π)
          (smartBase[ρ, M]) (smartBase[ρ, M]) :=
        (MeasurePreserving.id ρ).prod
          (measurePreserving_pi_comp_injective (gaussianReal 0 1) π.injective)
      refine ⟨(smartPathDisorderPerm π).prodCongr cz, (smartPathStatePerm π).prodCongr cz,
        (measurePreserving_smartPathDisorderPerm v π (hPold π hπ)).prod hczm,
        hbase.prod hczm, ?_, ?_⟩
      · intro p a
        have hz : cz p.2 = fun l => p.2 (π l) := funext (hcz p.2)
        have ha : cz a.2 = fun l => a.2 (π l) := funext (hcz a.2)
        change cavityFieldEnergyBg (VK[c, u, K]) ∅ t q φ φ (smartPathDisorderPerm π p.1) (cz p.2)
          (smartPathStatePerm π a.1, cz a.2) = _
        rw [hz, ha]
        exact cavityFieldEnergyBg_perm π (fun S => pairFieldSum_comp_perm c u π hπ S) t q φ
          p.1 p.2 a.1 a.2
      · intro j _ p a
        have hz : cz p.2 = fun l => p.2 (π l) := funext (hcz p.2)
        have ha : cz a.2 = fun l => a.2 (π l) := funext (hcz a.2)
        change u (cavityFieldVecBg ∅ t q φ φ (smartPathDisorderPerm π p.1) (cz p.2)
          (smartPathStatePerm π a.1, cz a.2) j) y = _
        rw [hz, ha, cavityFieldVecBg_perm t q φ π p.1 p.2 a.1 a.2 j])

/-- **(5.53), the symmetry step.** For the extended deleted system (energy `V_K`, fields at the
background angle `φ`, spin law `ρ`),
`E⟨A(y)²⟩ ≤ E⟨(α u(Y_{k₀}, y) - γ(y)) A_*(y)⟩ + 2 αD · cD`, where `A_*` omits the constraint `k₀`
(so `|A - A_*| ≤ cD`, (5.52)). Book hypotheses used: exchangeable rows and `|u| ≤ D`; the symmetry
of `u` is not needed here. -/
theorem sq_empiricalField_le_cavity_term (hu : PairPotential u w w₁ D) {K : Finset (Fin M)}
    {k₀ : Fin M} (hk₀ : k₀ ∈ K) {Pold : Measure (Fin M → Fin N → ℝ)}
    [IsProbabilityMeasure Pold]
    (hPold : ∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) →
      Pold.map (fun g l => g (π l)) = Pold)
    (v : ℝ≥0) {c α : ℝ} (hc : c = 1 / ((N : ℝ) + 1)) (hα : α = c * K.card) {γ : ℝ → ℝ}
    (hγb : ∀ y, |γ y| ≤ α * D) {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    (t q φ y : ℝ) :
    𝔼Bg⟨Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ, VK[c, u, K], ∅,
        t, q, φ, φ,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] ≤
      𝔼Bg⟨(α * u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k₀) y - γ y) *
          Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
        VK[c, u, K], ∅, t, q, φ, φ,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] +
        2 * (α * D) * (c * D) := by
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hV := hu.toFieldOn (M := M) c K
  have hVm : Measurable (VK[c, u, K] : (Fin M → ℝ) → ℝ) := hV.measurable
  have hB : ∀ S : Fin M → ℝ, (VK[c, u, K] : (Fin M → ℝ) → ℝ) S ≤ |c| * (K.card : ℝ) ^ 2 * D / 2 :=
    fun S => hV.le S
  have hum := hu.measurable_uncurry
  have hfm : Measurable fun z => u z y := hum.comp (measurable_id.prodMk measurable_const)
  have hprob : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (VK[c, u, K]) ∅ t q φ φ p.1 p.2)) := fun p =>
    isProbabilityMeasure_tilted_cavityFieldEnergyBg hVm hB ∅ t q φ φ p
  have hEm := measurable_cavityFieldEnergyBg (N := N) hVm ∅ t q φ φ
  have hY (k : Fin M) : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => cavityFieldVecBg ∅ t q φ φ r.1.1 r.1.2 r.2 k :=
    (measurable_pi_apply k).comp (measurable_cavityFieldVecBg ∅ t q φ φ)
  have hS (k : Fin M) : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) =>
      u (cavityFieldVecBg ∅ t q φ φ r.1.1 r.1.2 r.2 k) y := hfm.comp (hY k)
  have hsym := integral_integral_sq_empiricalFieldBg_eq hu hk₀ hPold v c γ (ρ := ρ) t q φ y
  rw [← hα] at hsym
  refine hsym.trans_le ?_
  have hF0 : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) =>
      α * u (cavityFieldVecBg ∅ t q φ φ r.1.1 r.1.2 r.2 k₀) y - γ y :=
    ((hS k₀).const_mul α).sub_const (γ y)
  have hF0b : ∀ (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ)),
      |α * u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k₀) y - γ y| ≤ 2 * (α * D) := fun p a => by
    refine (abs_sub _ _).trans ?_
    have : |α * u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k₀) y| ≤ α * D := by
      rw [abs_mul, abs_of_nonneg hα0]
      exact mul_le_mul_of_nonneg_left (hu.abs_le _ _) hα0
    linarith [hγb y]
  simpa only [abs_of_nonneg hc0] using
    integral_integral_tilted_mul_sum_le_erase (P := (smartPathDisorder Pold v).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) hEm hprob hk₀
      (F := fun k p a => u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k) y)
      (U := fun p a => α * u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k₀) y - γ y)
      (fun k _ => hS k) (fun _ _ p a => hu.abs_le _ _) hF0 hF0b c (γ y)

end Model

end SpinGlasses

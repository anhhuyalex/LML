/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Cavity.DecoupledOverlap
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.SiteSymmetry
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Cavity.Overlap
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Energy
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Geometry

/-!
# Symmetry between sites for vector spins (Talagrand, proof of Theorem 1.12.1)

* At `t = 1` the cavity Hamiltonian (1.375) is the vector SK energy of the `N + 1` site system
  whose couplings are `g` (old pairs) and `g'` (pairs with the cavity site).
* Relabelling the sites relabels the couplings through `pairPerm`, so if the law of the couplings
  is invariant under `pairPerm`, the disorder-averaged `R`-replica Gibbs average of a functional
  `Θ` is unchanged when the sites of all replicas are permuted.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace SpinGlasses

variable {α D : Type*} [MeasurableSpace α] [Fintype D]

/-- Relabelling the sites of the vector SK energy: the energy with couplings `g ∘ (pairPerm π).symm`
at the configuration `σ` is the energy with couplings `g` at the relabelled configuration
`σ ∘ π`. -/
theorem skVectorEnergy_comp_pairPerm {M : ℕ} (β : ℝ) (π : Equiv.Perm (Fin M))
    (g : FinPairs M → ℝ) (σ : Fin M → D → ℝ) :
    skVectorEnergy M β (g ∘ (pairPerm π).symm) σ = skVectorEnergy M β g (fun i => σ (π i)) := by
  rw [skVectorEnergy_eq_sum_components, skVectorEnergy_eq_sum_components]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  have := sum_pairs_pairPerm π g (fun i => σ i u)
  simp only [Function.comp_apply]
  exact this.symm

omit [MeasurableSpace α] in
/-- **The cavity Hamiltonian at `t = 1` is the `(N+1)`-site vector SK energy** of the couplings
`g`, `g'` assembled into one coupling family on pairs of `N + 1` sites. -/
theorem skVectorCavityEnergy_one {N : ℕ} (ξ : α → D → ℝ) (β : ℝ) (ρ q : D → D → ℝ)
    (gt : FinPairs (N + 1) → ℝ) (Y : D → ℝ) (σ : Fin (N + 1) → α) :
    skVectorCavityEnergy ξ N β ρ q
      (fun p => gt ⟨(p.val.1.castSucc, p.val.2.castSucc),
        Fin.castSucc_lt_castSucc_iff.mpr p.property⟩)
      (fun i => gt ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩) Y 1 σ =
      skVectorEnergy (N + 1) β gt (fun i => ξ (σ i)) := by
  rw [skVectorEnergy_succ_cavity]
  simp only [skVectorCavityEnergy_def]
  simp only [Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero, mul_zero]
  rw [mul_add]
  congr 1
  · congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ => by ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring

/-- The vector SK energy is jointly measurable in the couplings and the configuration. -/
theorem measurable_skVectorEnergy_joint {M : ℕ} (ξ : α → D → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (β : ℝ) :
    Measurable fun p : (FinPairs M → ℝ) × (Fin M → α) =>
      skVectorEnergy M β p.1 (fun i => ξ (p.2 i)) := by
  simp only [skVectorEnergy_def]
  refine measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_)
  refine ((measurable_pi_apply p).comp measurable_fst).mul (Finset.measurable_sum _ fun u _ => ?_)
  exact ((hξ u).comp ((measurable_pi_apply _).comp measurable_snd)).mul
    ((hξ u).comp ((measurable_pi_apply _).comp measurable_snd))

/-- **Symmetry between sites for the disorder average of a replica Gibbs average.**  If the law of
the couplings is invariant under the relabelling `g ↦ g ∘ (pairPerm π).symm`, permuting the sites
of all replicas does not change `𝔼 ⟨Θ⟩`. -/
theorem integral_skVector_replica_perm {M : ℕ} {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → D → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (β : ℝ) {P : Measure Ω} {gt : Ω → FinPairs M → ℝ}
    (hgt : Measurable gt)
    (hsym : ∀ π : Equiv.Perm (Fin M),
      Measure.map (fun ω => gt ω ∘ (pairPerm π).symm) P = Measure.map gt P)
    (π : Equiv.Perm (Fin M)) (Θ : (R → Fin M → α) → ℝ) (hΘ : Measurable Θ) :
    ∫ ω, ∫ σ : R → Fin M → α, Θ (fun r i => σ r (π i)) ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : Fin M => μ).tilted (fun a => skVectorEnergy M β (gt ω)
          (fun i => ξ (a i)))) ∂P =
      ∫ ω, ∫ σ : R → Fin M → α, Θ σ ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : Fin M => μ).tilted (fun a => skVectorEnergy M β (gt ω)
          (fun i => ξ (a i)))) ∂P := by
  set Φ : (FinPairs M → ℝ) → ℝ := fun g => ∫ σ : R → Fin M → α, Θ σ ∂(Measure.pi fun _ : R =>
    (Measure.pi fun _ : Fin M => μ).tilted (fun a => skVectorEnergy M β g
      (fun i => ξ (a i)))) with hΦ
  have hΦm : Measurable Φ :=
    measurable_integral_pi_tilted (μ := Measure.pi fun _ : Fin M => μ) (ι := R)
      (E := fun g a => skVectorEnergy M β g (fun i => ξ (a i)))
      (measurable_skVectorEnergy_joint ξ hξ β) (hΘ.comp measurable_snd)
  have hinner : ∀ ω, ∫ σ : R → Fin M → α, Θ (fun r i => σ r (π i)) ∂(Measure.pi fun _ : R =>
      (Measure.pi fun _ : Fin M => μ).tilted (fun a => skVectorEnergy M β (gt ω)
        (fun i => ξ (a i)))) = Φ (gt ω ∘ (pairPerm π.symm).symm) := by
    intro ω
    rw [integral_pi_tilted_comp_perm]
    simp only [hΦ, skVectorEnergy_comp_pairPerm]
  have hφ : AEMeasurable (fun ω => gt ω ∘ (pairPerm π.symm).symm) P :=
    (measurable_pi_iff.2 fun p => (measurable_pi_apply _).comp hgt).aemeasurable
  simp_rw [hinner]
  rw [← integral_map hφ hΦm.aestronglyMeasurable, hsym π.symm,
    integral_map hgt.aemeasurable hΦm.aestronglyMeasurable]

/-- The Gibbs measure of the `(N+1)`-site vector SK energy is a probability measure. -/
theorem isProbabilityMeasure_tilted_skVectorEnergy (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (N : ℕ) (β : ℝ) (g : FinPairs (N + 1) → ℝ) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin (N + 1) => μ).tilted
      (fun a => skVectorEnergy (N + 1) β g (fun i => ξ (a i)))) :=
  isProbabilityMeasure_tilted_skVectorEnergy_of_sum_sq_le μ ξ hξ r hbound (N + 1) β g

/-- The disorder average of a bounded measurable function of the replicas has an integrable Gibbs
average for the `(N+1)`-site vector SK energy. -/
theorem integrable_integral_skVectorEnergy {N d : ℕ} {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (β : ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {gt : Ω → FinPairs (N + 1) → ℝ} (hgt : Measurable gt)
    (G : (R → Fin (N + 1) → α) → ℝ) (hG : Measurable G) (hGb : ∃ M, ∀ x, |G x| ≤ M) :
    Integrable (fun ω => ∫ x, G x ∂(Measure.pi fun _ : R =>
      (Measure.pi fun _ : Fin (N + 1) => μ).tilted
        (fun x => skVectorEnergy (N + 1) β (gt ω) (fun i => ξ (x i))))) P :=
  integrable_integral_pi_tilted (ι := R) (P := P) (μ := Measure.pi fun _ : Fin (N + 1) => μ)
    (E := fun ω x => skVectorEnergy (N + 1) β (gt ω) (fun i => ξ (x i)))
    ((measurable_skVectorEnergy_joint ξ hξ β).comp
      (f := fun p : Ω × (Fin (N + 1) → α) => (gt p.1, p.2)) (by fun_prop))
    (hG.comp measurable_snd) (fun _ => hGb.choose_spec)

/-- **Symmetry between sites** (Eq. (1.383)): for two replicas, `ν((R - T) (R - T)) =
ν((ε^a_u ε^b_v - T) (R - T))`, where `R - T` is the centered overlap of the replicas `a`, `b` and
`ε` the last spin. -/
theorem skVector_overlap_variance_eq_last_spin {N d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {gt : Ω → FinPairs (N + 1) → ℝ}
    (hgt : Measurable gt)
    (hsym : ∀ π : Equiv.Perm (Fin (N + 1)),
      Measure.map (fun ω => gt ω ∘ (pairPerm π).symm) P = Measure.map gt P)
    (a b : Fin 2) (T : Fin d → Fin d → ℝ) (u v : Fin d) (hTb : |T u v| ≤ d) :
    ∫ ω, ∫ σ : Fin 2 → Fin (N + 1) → α, skVectorOverlapDeviation ξ N a b T u v σ ^ 2
        ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
          (fun x => skVectorEnergy (N + 1) β (gt ω) (fun i => ξ (x i)))) ∂P =
      ∫ ω, ∫ σ : Fin 2 → Fin (N + 1) → α,
        skVectorLastSpinDeviation ξ N a b T u v σ * skVectorOverlapDeviation ξ N a b T u v σ
        ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
          (fun x => skVectorEnergy (N + 1) β (gt ω) (fun i => ξ (x i)))) ∂P := by
  have hprob := fun ω => isProbabilityMeasure_tilted_skVectorEnergy μ ξ hξ hbound N β (gt ω)
  have hHm := measurable_skVectorOverlapDeviation (N := N) ξ hξ a b T u v
  have hem (s : Fin (N + 1)) : Measurable fun σ : Fin 2 → Fin (N + 1) → α =>
      (ξ (σ a s) u * ξ (σ b s) v - T u v) * skVectorOverlapDeviation ξ N a b T u v σ :=
    ((((hξ u).comp ((measurable_pi_apply s).comp (measurable_pi_apply a))).mul
      ((hξ v).comp ((measurable_pi_apply s).comp (measurable_pi_apply b)))).sub
        measurable_const).mul hHm
  have heb (s : Fin (N + 1)) (σ : Fin 2 → Fin (N + 1) → α) : |(ξ (σ a s) u * ξ (σ b s) v - T u v) *
      skVectorOverlapDeviation ξ N a b T u v σ| ≤ (d + d) * (d + d) :=
    abs_mul_le_mul_of_abs_le
      ((abs_sub _ _).trans (add_le_add (abs_spin_mul_le ξ hbound _ _ u v) hTb))
      (abs_skVectorOverlapDeviation_le ξ hbound a b T u v hTb σ)
  have h := functional_average_sub_mul_eq_coordinate (Fin.last N)
    (fun f : (Fin 2 → Fin (N + 1) → α) → ℝ => ∫ ω, ∫ σ, f σ ∂(Measure.pi fun _ : Fin 2 =>
      (Measure.pi fun _ : Fin (N + 1) => μ).tilted
        (fun x => skVectorEnergy (N + 1) β (gt ω) (fun i => ξ (x i)))) ∂P)
    (fun i σ => ξ (σ a i) u * ξ (σ b i) v) (T u v) (skVectorOverlapDeviation ξ N a b T u v)
    (fun c f => by simp only [integral_const_mul])
    (integral_integral_finset_sum_of_bound P _ Finset.univ _ (fun s _ => hem s)
      (fun s _ => ⟨_, heb s⟩) fun s _ =>
        integrable_integral_skVectorEnergy μ ξ hξ β hgt _ (hem s) ⟨_, heb s⟩)
    fun s => by
      have key := integral_skVector_replica_perm (R := Fin 2) μ ξ hξ β hgt hsym
        (Equiv.swap s (Fin.last N)) _ (hem (Fin.last N))
      have hpt (σ : Fin 2 → Fin (N + 1) → α) : skVectorOverlapDeviation ξ N a b T u v
          (fun r i => σ r (Equiv.swap s (Fin.last N) i)) =
            skVectorOverlapDeviation ξ N a b T u v σ := by
        simp only [skVectorOverlapDeviation_def]
        rw [Equiv.sum_comp (Equiv.swap s (Fin.last N)) fun i => ξ (σ a i) u * ξ (σ b i) v]
      simpa only [hpt, Equiv.swap_apply_right] using key
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← skVectorOverlapDeviation_def, ← sq,
    ← skVectorLastSpinDeviation_def] using h

end SpinGlasses

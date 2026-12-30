/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.CavityPath
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Ising
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Cavity.Derivative
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Cavity.Comparison
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityOuterDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKLastSpinGaussian
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTiltedShift
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TrigSquareParam
public import TauCeti.Probability.Independence.Map
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# Derivative-level bridge from vector cavity to scalar cavity

This file formalizes the bridge between the vector cavity derivative of Section 1.12
(`hasDerivAt_skVectorCavityAverage`) and the scalar SK cavity derivative of Section 1.6
(`hasDerivAt_integral_sk_cavity_path_square`).

For one-component spins ($d = 1$), spin map $\xi_1(\varepsilon) = \varepsilon \in \mathbb{R}$,
$\rho = 1$, and tilted base measure $\mu_h = \text{count}.\text{tilted}(h \cdot \varepsilon)$:
1. The vector Hamiltonian plus the one-site field equals the scalar cavity energy $E(s)$
   (for $s = \arccos \sqrt{t}$) plus the configuration-independent constant
   $(1 - t) \frac{\beta^2}{2}(1 - q)$ (`skVectorCavityEnergy_ising_eq`).
2. At the replica integral level, this constant cancels exactly, identifying the vector and
   scalar Gibbs averages for every fixed disorder realization (`skVectorCavityGibbs_ising_eq`).
3. Gaussian noise on the scalar disorder space satisfies the hypotheses of Proposition 1.12.4
   (`skVectorCavityGaussianData_disorderLaw_ising`).
4. The disorder average depends only on the covariances of the Gaussian data
   (`SKVectorCavityGaussianData.integral_gibbs_eq`), so by Fubini the disorder expectation
   functions coincide on $[0, 1]$ for all Gaussian data (`skVectorCavityAverage_ising_eq`).
5. Transferring the derivative along `HasDerivAt.congr_of_eventuallyEq` establishes the
   derivative of the scalar cavity path from the vector engine
   (`hasDerivAt_ising_cavity_path_of_vector`), and `HasDerivAt.unique` confirms that the
   vector derivative value equals the scalar derivative value.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Topology

namespace SpinGlasses

local notation "ξ₁" => fun (ε : ℤˣ) (_ : Fin 1) => ((ε : ℤ) : ℝ)

/-! ### S1. Spin dictionary -/

theorem ising_spin_sq_sum_le_one (ε : ℤˣ) : ∑ u : Fin 1, (ξ₁ ε u) ^ 2 ≤ 1 := by
  simp only [Fin.sum_univ_one, Int.cast_units_sq, le_refl]

/-! ### S2. Energy dictionary -/

/-- **The cavity energy dictionary**: for one-component spins and `s = arccos √t`,
the vector cavity Hamiltonian plus the one-site field matches the scalar cavity energy
up to the configuration-independent constant `(1 - t) * (β² / 2 * (1 - q))`. -/
theorem skVectorCavityEnergy_ising_eq (N : ℕ) (β q h t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g' : FinPairs N → ℝ) (ω : (Fin N → ℝ) × ℝ) (σ : Fin (N + 1) → ℤˣ) :
    skVectorCavityEnergy ξ₁ N β (fun _ _ => 1) (fun _ _ => q) g' ω.1
        (fun _ => β * Real.sqrt q * ω.2) t σ +
      ∑ i : Fin (N + 1), h * ((σ i : ℤ) : ℝ) =
    skCavityPathEnergy N β q h (Real.arccos (Real.sqrt t)) g' ω σ +
      (1 - t) * (β ^ 2 / 2 * (1 - q)) := by
  have hcos : Real.cos (Real.arccos (Real.sqrt t)) = Real.sqrt t := by
    have h1 : Real.sqrt t ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ht1
    have h2 : -1 ≤ Real.sqrt t := by
      linarith [Real.sqrt_nonneg t]
    exact Real.cos_arccos h2 h1
  have hsin : Real.sin (Real.arccos (Real.sqrt t)) = Real.sqrt (1 - t) := by
    rw [Real.sin_arccos, Real.sq_sqrt ht0]
  simp only [skVectorCavityEnergy_def, skCavityPathEnergy_def]
  simp only [Fin.sum_univ_one]
  rw [hcos, hsin]
  have hsq : ((σ (Fin.last N) : ℤ) : ℝ) * ((σ (Fin.last N) : ℤ) : ℝ) = 1 := by
    rw [← sq, Int.cast_units_sq]
  rw [hsq]
  have hfield : (∑ i : Fin (N + 1), h * ((σ i : ℤ) : ℝ)) =
      h * ∑ i : Fin (N + 1), ((σ i : ℤ) : ℝ) := by
    rw [Finset.mul_sum]
  rw [hfield]
  simp only [mul_assoc]
  set Sp : ℝ := ∑ p : FinPairs N, g' p * (((σ p.val.1.castSucc : ℤ) : ℝ) *
    ((σ p.val.2.castSucc : ℤ) : ℝ))
  set Si : ℝ := ∑ i : Fin N, ω.1 i * ((σ i.castSucc : ℤ) : ℝ)
  set Sh : ℝ := ∑ i : Fin (N + 1), ((σ i : ℤ) : ℝ)
  ring

/-! ### S3. Gibbs-average dictionary -/

/-- **Pointwise equality of replica Gibbs averages**: for every fixed disorder configuration,
the vector replica average under `μ_h` equals the scalar replica average under counting
measure. -/
theorem skVectorCavityGibbs_ising_eq {R : Type*} [Fintype R] (N : ℕ) (β q h t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g' : FinPairs N → ℝ) (ω : (Fin N → ℝ) × ℝ)
    (Ψ : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ σ, Ψ σ ∂(Measure.pi fun _ : R =>
      (Measure.pi fun _ : Fin (N + 1) =>
        Measure.count.tilted (fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))).tilted
          (skVectorCavityEnergy ξ₁ N β (fun _ _ => 1) (fun _ _ => q) g' ω.1
            (fun _ => β * Real.sqrt q * ω.2) t)) =
      ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted
        (skCavityPathEnergy N β q h (Real.arccos (Real.sqrt t)) g' ω)) := by
  have htilt : (Measure.pi fun _ : Fin (N + 1) =>
        Measure.count.tilted (fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))).tilted
          (skVectorCavityEnergy ξ₁ N β (fun _ _ => 1) (fun _ _ => q) g' ω.1
            (fun _ => β * Real.sqrt q * ω.2) t) =
      Measure.count.tilted (fun σ =>
        skCavityPathEnergy N β q h (Real.arccos (Real.sqrt t)) g' ω σ +
          (1 - t) * (β ^ 2 / 2 * (1 - q))) := by
    rw [tilted_pi_count_tilted]
    congr 1
    funext σ
    rw [add_comm]
    exact skVectorCavityEnergy_ising_eq N β q h t ht0 ht1 g' ω σ
  simp_rw [htilt]
  exact integral_pi_count_tilted_add_const _ _ Ψ


/-! ### S4. Gaussian disorder data -/

/-- **Gaussian disorder data on the scalar space**: the product Gaussian measure on
`(FinPairs N → ℝ) × ((Fin N → ℝ) × ℝ)` satisfies the joint Gaussianity and covariance
hypotheses of `SKVectorCavityGaussianData` with `d = 1` and `Y_u = β √q ω₂.2`. -/
theorem skVectorCavityGaussianData_disorderLaw_ising (N : ℕ) (β q : ℝ) (hq : 0 ≤ β ^ 2 * q) :
    SKVectorCavityGaussianData
      ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
        ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)))
      N β (fun _ _ : Fin 1 => q)
      (fun p ω => ω.1 p)
      (fun i ω => ω.2.1 i)
      (fun _ ω => β * Real.sqrt q * ω.2.2) := by
  set P := (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
    ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)) with hP
  have hZ : MeasurePreserving (fun ω : (FinPairs N → ℝ) × (Fin N → ℝ) × ℝ => ω.2.2) P
      (gaussianReal 0 1) := measurePreserving_snd.comp measurePreserving_snd
  have hZ' : HasGaussianLaw (fun ω : (FinPairs N → ℝ) × (Fin N → ℝ) × ℝ => ω.2.2) P :=
    ⟨hZ.aemeasurable, by rw [hZ.map_eq]; infer_instance⟩
  have hA := measurePreserving_prodAssoc (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) (gaussianReal 0 1)
  have hc : MeasurePreserving (fun ω : (FinPairs N → ℝ) × (Fin N → ℝ) × ℝ =>
      Sum.elim (ω.1 ·) (ω.2.1 ·)) P (Measure.pi fun _ => gaussianReal 0 1) := by
    convert (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : FinPairs N ⊕ Fin N => ℝ)
      fun _ => gaussianReal 0 1).comp (measurePreserving_fst.comp hA.symm) using 1
    ext ω (p | i) <;> rfl
  refine .of_indepFun hc (by simpa using hZ'.map_fun (.pi fun _ : Fin 1 => (β * √q) • .id ℝ ℝ))
    (fun _ => by fun_prop) (fun _ => ?_) (fun _ _ => ?_) ?_
  · exact (integral_const_mul _ _).trans (by
      rw [show ∫ ω, ω.2.2 ∂P = 0 from (hZ.integral_comp_of_aestronglyMeasurable
        aestronglyMeasurable_id).trans integral_id_gaussianReal, mul_zero])
  · have h (z : ℝ) : β * √q * z * (β * √q * z) = β ^ 2 * q * z ^ 2 := by
      obtain rfl | hβ := eq_or_ne β 0
      · ring
      linear_combination β ^ 2 * z ^ 2 *
        Real.mul_self_sqrt (nonneg_of_mul_nonneg_right hq (pow_pos (abs_pos.2 hβ) 2 |>.trans_eq
          (sq_abs β)))
    have h2 : ∫ ω, ω.2.2 ^ 2 ∂P = 1 := (hZ.integral_comp_of_aestronglyMeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable).trans integral_sq_gaussianReal_zero_one
    simp only [h, integral_const_mul, h2, mul_one]
  · rw [hP, ← hA.map_eq, ProbabilityTheory.indepFun_map_iff_comp hA.aemeasurable
      (hA.map_eq ▸ hc.aemeasurable) (by fun_prop)]
    exact indepFun_prod (X := fun x : (FinPairs N → ℝ) × (Fin N → ℝ) => Sum.elim (x.1 ·) (x.2 ·))
      (Y := fun z (_ : Fin 1) => β * √q * z) (measurable_pi_iff.2 (Sum.forall.2
        ⟨fun p => (measurable_pi_apply p).comp measurable_fst,
          fun i => (measurable_pi_apply i).comp measurable_snd⟩)) (by fun_prop)

/-! ### S5. Integrability of replica Gibbs averages -/

/-- Integrability of vector cavity replica Gibbs averages under finite disorder measures. -/
theorem integrable_skVectorCavityGibbs {Ω R α : Type*} [MeasurableSpace Ω] [Fintype R]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {D : Type*} [Fintype D] (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    {P : Measure Ω} [IsFiniteMeasure P]
    (g : FinPairs N → Ω → ℝ) (g' : Fin N → Ω → ℝ) (Y : D → Ω → ℝ)
    (hgm : ∀ p, Measurable (g p)) (hg'm : ∀ i, Measurable (g' i)) (hYm : ∀ u, Measurable (Y u))
    (t : ℝ) (G : (R → Fin (N + 1) → α) → ℝ) (hG : Measurable G)
    {M : ℝ} (hGb : ∀ σ, |G σ| ≤ M) :
    Integrable (fun ω => ∫ σ, G σ ∂(Measure.pi fun _ : R =>
      (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
        (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t))) P :=
  integrable_integral_pi_tilted (μ := Measure.pi fun _ : Fin (N + 1) => μ)
    (measurable_skVectorCavityEnergy_joint ξ hξ N β ρ q hgm hg'm hYm t)
    (hG.comp measurable_snd) (fun _ => hGb)

/-- **The disorder average depends only on the covariances.** Two families of Gaussian data with the
same `N`, `β` and `q`, possibly on different probability spaces, give the same expected Gibbs
average of a bounded function of the replicas, at every time of the cavity path. -/
theorem SKVectorCavityGaussianData.integral_gibbs_eq {Ω Ω' R α D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Fintype R] [MeasurableSpace α] [Fintype D] (μ : Measure α)
    [IsProbabilityMeasure μ] (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) {N : ℕ}
    {β : ℝ} (ρ : D → D → ℝ) {q : D → D → ℝ} {P : Measure Ω} {P' : Measure Ω'}
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : D → Ω → ℝ}
    {k : FinPairs N → Ω' → ℝ} {k' : Fin N → Ω' → ℝ} {Z : D → Ω' → ℝ}
    (hn : SKVectorCavityGaussianData P N β q g g' Y)
    (hn' : SKVectorCavityGaussianData P' N β q k k' Z) (t : ℝ)
    {G : (R → Fin (N + 1) → α) → ℝ} (hG : Measurable G) {M : ℝ} (hGb : ∀ σ, |G σ| ≤ M) :
    ∫ ω, ∫ σ, G σ ∂(Measure.pi fun _ : R => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
        (skVectorCavityEnergy ξ N β ρ q (g · ω) (g' · ω) (Y · ω) t)) ∂P =
      ∫ ω, ∫ σ, G σ ∂(Measure.pi fun _ : R => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
        (skVectorCavityEnergy ξ N β ρ q (k · ω) (k' · ω) (Z · ω) t)) ∂P' := by
  have hlaw := map_eq_of_integral_mul_eq
    (X := fun k ω => Sum.elim (Sum.elim (g · ω) (g' · ω)) (Y · ω) k)
    (Y := fun j ω => Sum.elim (Sum.elim (k · ω) (k' · ω)) (Z · ω) j)
    hn.hasGaussianLaw hn'.hasGaussianLaw
    (Sum.rec (Sum.rec hn.integral_old_coupling hn.integral_new_coupling) hn.integral_field)
    (Sum.rec (Sum.rec hn'.integral_old_coupling hn'.integral_new_coupling) hn'.integral_field)
    (Sum.rec
      (fun a => Sum.rec
        (fun b => (hn.integral_coupling_mul_coupling a b).trans
          (hn'.integral_coupling_mul_coupling a b).symm)
        fun v => (hn.integral_coupling_mul_field a v).trans
          (hn'.integral_coupling_mul_field a v).symm)
      fun u => Sum.rec
        (fun b => (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)).trans
          (((hn.integral_coupling_mul_field b u).trans
            (hn'.integral_coupling_mul_field b u).symm).trans
              (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _))))
        fun v => (hn.integral_field_mul_field u v).trans (hn'.integral_field_mul_field u v).symm)
  have := hn.hasGaussianLaw.isGaussian_map
  have hm := (integrable_skVectorCavityGibbs μ ξ hξ N β ρ q
    (P := P.map fun ω j => Sum.elim (Sum.elim (g · ω) (g' · ω)) (Y · ω) j)
    (fun p z => z (.inl (.inl p))) (fun i z => z (.inl (.inr i))) (fun u z => z (.inr u))
    (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _)
    (fun _ => measurable_pi_apply _) t G hG hGb).aestronglyMeasurable
  exact ((integral_map hn.hasGaussianLaw.aemeasurable hm).symm.trans (by rw [hlaw])).trans
    (integral_map hn'.hasGaussianLaw.aemeasurable (hlaw ▸ hm))

/-! ### S6. Disorder average equality (Milestone A1) -/

/-- **Equality of cavity expectation functions (Milestone A1)**: for one-component spins and any
Gaussian data of the cavity path, the disorder expectation of the vector cavity Gibbs average
equals the scalar cavity path integral on `[0, 1]`. -/
theorem skVectorCavityAverage_ising_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (N n : ℕ)
    (β q h t : ℝ) {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : Fin 1 → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β (fun _ _ => q) g g' Y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ ω, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ ∂(Measure.pi fun _ : Fin n =>
        (Measure.pi fun _ : Fin (N + 1) =>
          Measure.count.tilted (fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))).tilted
            (skVectorCavityEnergy ξ₁ N β (fun _ _ => 1) (fun _ _ => q)
              (g · ω) (g' · ω) (Y · ω) t)) ∂P =
      ∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
            (skCavityPathEnergy N β q h (Real.arccos (Real.sqrt t)) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  have hq : 0 ≤ β ^ 2 * q :=
    (integral_nonneg fun ω => mul_self_nonneg _).trans_eq (hn.integral_field_mul_field 0 0)
  have hn' := skVectorCavityGaussianData_disorderLaw_ising N β q hq
  have hfb (σ : Fin n → Fin (N + 1) → ℤˣ) : |f σ| ≤ ∑ σ, |f σ| :=
    Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
  have hgibbs (ω : (FinPairs N → ℝ) × (Fin N → ℝ) × ℝ) :=
    skVectorCavityGibbs_ising_eq N β q h t ht0 ht1 ω.1 ω.2 f
  have hint := integrable_skVectorCavityGibbs
    (Measure.count.tilted (fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))) ξ₁ (fun _ => measurable_of_finite _)
    N β (fun _ _ => 1) (fun _ _ => q) (P := (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
      ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)))
    _ _ _ hn'.measurable_old_coupling
    hn'.measurable_new_coupling hn'.measurable_field t f (measurable_of_finite _) hfb
  exact ((hn.integral_gibbs_eq _ _ (fun _ => measurable_of_finite _) _ hn' t
    (measurable_of_finite _) hfb).trans (integral_congr_ae (ae_of_all _ hgibbs))).trans
      (integral_prod _ (hint.congr (ae_of_all _ hgibbs)))

/-! ### S7. Derivative transfer (Milestones A2 and A3) -/

/-- **Milestone A2: Scalar cavity path derivative transferred from the vector engine.** The Gaussian
data `(g, g', Y)` of the vector model may be any with the covariances of the cavity path;
`skVectorCavityGaussianData_disorderLaw_ising` gives the ones on the scalar disorder space. -/
theorem hasDerivAt_ising_cavity_path_of_vector {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (N n : ℕ) (β q h t : ℝ) {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ}
    {Y : Fin 1 → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β (fun _ _ => q) g g' Y) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    HasDerivAt (fun u =>
      ∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
            (skCavityPathEnergy N β q h (Real.arccos (Real.sqrt u)) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      (β ^ 2 / 2 * ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin 1, ∑ v : Fin 1,
          skVectorCavityAverage (Measure.count.tilted fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))
            ξ₁ N β (fun _ _ => 1) (fun _ _ => q) P g g' Y t (fun σ =>
            f (fun c => σ (some (some c))) * ξ₁ (σ (some (some a)) (Fin.last N)) u *
              ξ₁ (σ (some (some b)) (Fin.last N)) v *
              (skVectorCavityOverlap ξ₁ N (σ (some (some a))) (σ (some (some b))) u v -
                if a = b then 1 else q)) -
        (n : ℝ) * β ^ 2 * ∑ a : Fin n, ∑ u : Fin 1, ∑ v : Fin 1,
          skVectorCavityAverage (Measure.count.tilted fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))
            ξ₁ N β (fun _ _ => 1) (fun _ _ => q) P g g' Y t (fun σ =>
            f (fun c => σ (some (some c))) * ξ₁ (σ (some (some a)) (Fin.last N)) u *
              ξ₁ (σ (some none) (Fin.last N)) v *
              (skVectorCavityOverlap ξ₁ N (σ (some (some a))) (σ (some none)) u v - q)) -
        (n : ℝ) * (β ^ 2 / 2) * ∑ u : Fin 1, ∑ v : Fin 1,
          skVectorCavityAverage (Measure.count.tilted fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))
            ξ₁ N β (fun _ _ => 1) (fun _ _ => q) P g g' Y t (fun σ =>
            f (fun c => σ (some (some c))) * ξ₁ (σ (some none) (Fin.last N)) u *
              ξ₁ (σ (some none) (Fin.last N)) v *
              (skVectorCavityOverlap ξ₁ N (σ (some none)) (σ (some none)) u v - 1)) +
        (n : ℝ) * ((n : ℝ) + 1) / 2 * β ^ 2 * ∑ u : Fin 1, ∑ v : Fin 1,
          skVectorCavityAverage (Measure.count.tilted fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))
            ξ₁ N β (fun _ _ => 1) (fun _ _ => q) P g g' Y t (fun σ =>
            f (fun c => σ (some (some c))) * ξ₁ (σ (some none) (Fin.last N)) u *
              ξ₁ (σ none (Fin.last N)) v *
              (skVectorCavityOverlap ξ₁ N (σ (some none)) (σ none) u v - q))) t := by
  have := hn.hasGaussianLaw.isProbabilityMeasure
  have hd_vec := hasDerivAt_skVectorCavityAverage
    (Measure.count.tilted (fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))) ξ₁
    (fun u => measurable_of_finite _) ising_spin_sq_sum_le_one N β (fun _ _ => 1) (fun _ _ => q)
    (fun _ _ => rfl) f (measurable_of_finite _)
    (fun σ => Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ σ)) hn ht.1 ht.2
  simp only [Fintype.card_fin] at hd_vec
  refine hd_vec.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact (skVectorCavityAverage_ising_eq N n β q h u hn hu.1.le hu.2.le f).symm

/-- **Milestone A3: The vector derivative value equals the scalar derivative value.** -/
theorem ising_cavity_path_deriv_eq_scalar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (N n : ℕ)
    (β q h t : ℝ) {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : Fin 1 → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β (fun _ _ => q) g g' Y)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    (β ^ 2 / 2 * ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin 1, ∑ v : Fin 1,
        skVectorCavityAverage (Measure.count.tilted fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))
          ξ₁ N β (fun _ _ => 1) (fun _ _ => q) P g g' Y t (fun σ =>
          f (fun c => σ (some (some c))) * ξ₁ (σ (some (some a)) (Fin.last N)) u *
            ξ₁ (σ (some (some b)) (Fin.last N)) v *
            (skVectorCavityOverlap ξ₁ N (σ (some (some a))) (σ (some (some b))) u v -
              if a = b then 1 else q)) -
      (n : ℝ) * β ^ 2 * ∑ a : Fin n, ∑ u : Fin 1, ∑ v : Fin 1,
        skVectorCavityAverage (Measure.count.tilted fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))
          ξ₁ N β (fun _ _ => 1) (fun _ _ => q) P g g' Y t (fun σ =>
          f (fun c => σ (some (some c))) * ξ₁ (σ (some (some a)) (Fin.last N)) u *
            ξ₁ (σ (some none) (Fin.last N)) v *
            (skVectorCavityOverlap ξ₁ N (σ (some (some a))) (σ (some none)) u v - q)) -
      (n : ℝ) * (β ^ 2 / 2) * ∑ u : Fin 1, ∑ v : Fin 1,
        skVectorCavityAverage (Measure.count.tilted fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))
          ξ₁ N β (fun _ _ => 1) (fun _ _ => q) P g g' Y t (fun σ =>
          f (fun c => σ (some (some c))) * ξ₁ (σ (some none) (Fin.last N)) u *
            ξ₁ (σ (some none) (Fin.last N)) v *
            (skVectorCavityOverlap ξ₁ N (σ (some none)) (σ (some none)) u v - 1)) +
      (n : ℝ) * ((n : ℝ) + 1) / 2 * β ^ 2 * ∑ u : Fin 1, ∑ v : Fin 1,
        skVectorCavityAverage (Measure.count.tilted fun ε : ℤˣ => h * ((ε : ℤ) : ℝ))
          ξ₁ N β (fun _ _ => 1) (fun _ _ => q) P g g' Y t (fun σ =>
          f (fun c => σ (some (some c))) * ξ₁ (σ (some none) (Fin.last N)) u *
            ξ₁ (σ none (Fin.last N)) v *
            (skVectorCavityOverlap ξ₁ N (σ (some none)) (σ none) u v - q))) =
      ∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          f (fun r => τ (some (some r))) *
            replicaPairCombination (skCavityPathKernel N β q) τ
        ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
          (skCavityPathEnergy N β q h (Real.arccos (Real.sqrt t)) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  simp only [replicaPairCombination_fin]
  exact (hasDerivAt_ising_cavity_path_of_vector N n β q h t hn ht f).unique
    (hasDerivAt_integral_sk_cavity_path_square N n β q h t hq ht f)

end SpinGlasses

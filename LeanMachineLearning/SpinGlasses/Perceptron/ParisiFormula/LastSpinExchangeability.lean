/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SpinExchangeability
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SpinIncrement
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Gibbs.AnnealedReplicaSymmetry
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.SpinArrayLimit

/-!
# The last spin of the perceptron is exchangeable with the others

Consider two replicas in a perturbed perceptron with `N + 1` spins. By symmetry, the product of
their last spins can be replaced by the overlap in averages with a function of the overlap. The
overlap of the first `N` spins differs from the full overlap by at most `2 / (N + 1)`, so the same
holds for it in the limit `N → ∞`. The comparison with the smaller system of `SpinIncrement.lean`
turns this into a statement about a fresh spin in its cavity field. It is the hypothesis on the
fresh spin in `AddedSpinLimit.lean`.

## Main results

* `SpinGlasses.integral_replicas_perturbedPerceptron_snoc`: two replicas with the last spin written
  separately.
* `SpinGlasses.abs_integral_last_spin_mul_sub_le`: the replacement for finite `N`, for any law of
  the replicas that is invariant under permutations of the sites.
* `SpinGlasses.tendsto_integral_last_spin_mul_sub`: the replacement in the limit.
* `SpinGlasses.tendsto_integral_cavity_spin_mul_sub`: the replacement for a fresh spin in its cavity
  field, in the limit.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, Eq. (7.17).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix BoundedContinuousFunction

namespace SpinGlasses

open scoped IsingPerturbation PerturbedPerceptron

variable {Θ : Type*} {f : Θ → ℝ → ℝ}

/-- The disorder of the perceptron: the patterns and the tensors of the perturbation. -/
scoped macro "disorder[" M:term ", " N:term "]" : term =>
  `((Fin $M → Fin $N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin $N) → ℝ))

/-- **Two replicas of the perturbed perceptron, with the last spin written separately.** -/
theorem integral_replicas_perturbedPerceptron_snoc {N M : ℕ} (hf : ∀ θ, Measurable (f θ))
    (τ : Fin M → Θ) (s : ℝ) (y : ℕ → ℝ) (g : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ σ, g (σ 0) (σ 1) ∂((patternLaw[M, N + 1].prod tensorField[N + 1]).bind fun z =>
        Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ =>
          energy[N + 1, f, τ, s, y, σ, z]) =
      ∫ z, ∫ σ : Fin 2 → (Fin N → ℤˣ) × ℤˣ, g snoc[σ 0] snoc[σ 1]
        ∂(Measure.pi fun _ => Measure.count.tilted fun a => energy[N + 1, f, τ, s, y, snoc[a], z])
          ∂(patternLaw[M, N + 1].prod tensorField[N + 1]) := by
  have hm : ∀ σ : Fin (N + 1) → ℤˣ, Measurable fun z : disorder[M, N + 1] =>
      energy[N + 1, f, τ, s, y, σ, z] := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      measurable_perturbedPerceptron_energy (N := N + 1) (fun a => hf (τ a)) s y
  have hG := measurable_count_tilted (fun (z : disorder[M, N + 1]) (σ : Fin (N + 1) → ℤˣ) =>
        energy[N + 1, f, τ, s, y, σ, z]) hm
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : (Fin (N + 1) → ℤˣ) × (Fin (N + 1) → ℤˣ) =>
    ‖g p.1 p.2‖).bddAbove
  refine (Measure.integral_bind_infinitePi_comp (P := patternLaw[M, N + 1].prod tensorField[N + 1])
    (S := Fin 2) (e := Fin.val) hG Fin.val_injective
    (g := fun σ => g (σ 0) (σ 1)) (measurable_of_finite _).stronglyMeasurable
    (C := C) fun σ => hC ⟨(σ 0, σ 1), rfl⟩).trans ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  let e : (Fin N → ℤˣ) × ℤˣ ≃ (Fin (N + 1) → ℤˣ) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => ℤˣ)
  have h2 (μ : Measure (Fin (N + 1) → ℤˣ)) [IsFiniteMeasure μ] :=
    integral_pi_fin_two μ g
  dsimp only
  rw [integral_pi_fin_two, integral_pi_fin_two _ fun a b => g snoc[a] snoc[b],
    integral_count_tilted_equiv e]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  exact integral_count_tilted_equiv e _ _

/-- The overlap of the first `N` spins and the overlap of all `N + 1` spins differ by at most
`2 / (N + 1)`. -/
private theorem abs_overlap_castSucc_sub_overlap_le {N : ℕ} (σ τ : Fin (N + 1) → ℤˣ) :
    |overlap[N, fun i : Fin N => σ i.castSucc, fun i : Fin N => τ i.castSucc] -
      overlap[N + 1, σ, τ]| ≤ 2 / (N + 1) := by
  have h := abs_overlap_snoc_sub_le (fun i : Fin N => σ i.castSucc, σ (Fin.last N))
    (fun i : Fin N => τ i.castSucc, τ (Fin.last N))
  have e (σ : Fin (N + 1) → ℤˣ) :
      Fin.snoc (α := fun _ => ℤˣ) (fun i : Fin N => σ i.castSucc) (σ (Fin.last N)) = σ :=
    Fin.snoc_init_self σ
  simp only [e] at h
  rwa [abs_sub_comm]

/-- If two functions of two replicas in a finite space differ by at most `η`, then their means
differ by at most `η`. -/
private theorem abs_integral_two_replicas_sub_le {K S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Measure (K → S)) [IsProbabilityMeasure Q] {g h : S → S → ℝ}
    {η : ℝ} (hgh : ∀ σ τ, |g σ τ - h σ τ| ≤ η) (k k' : K) :
    |∫ σ, g (σ k) (σ k') ∂Q - ∫ σ, h (σ k) (σ k') ∂Q| ≤ η := by
  have hint (g : S → S → ℝ) : Integrable (fun σ : K → S => g (σ k) (σ k')) Q := by
    have hg : Measurable (Function.uncurry g) := measurable_of_finite _
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : S × S => ‖g p.1 p.2‖).bddAbove
    exact .of_bound (hg.comp (f := fun σ : K → S => (σ k, σ k'))
      (by fun_prop)).aestronglyMeasurable B (ae_of_all _ fun σ => hB ⟨(σ k, σ k'), rfl⟩)
  rw [← integral_sub (hint g) (hint h)]
  exact norm_integral_le_of_ae_norm_le (μ := Q) (C := η)
    (f := fun σ => g (σ k) (σ k') - h (σ k) (σ k')) (ae_of_all _ fun σ => hgh (σ k) (σ k'))

/-- **The last spin is exchangeable with the others.** Let the joint law `Q` of configurations with
`N + 1` spins be invariant under permutations of the sites. Let `R` be the overlap of the first `N`
spins of two of the configurations, and let `z₁`, `z₂` be their last spins. The averages of
`D(R) z₁ z₂` and of `R D(R)` differ by at most `2 η`, if the measurable function `D` is bounded and
`η` bounds the oscillation of `D` and of `x D(x)` over the distance `2 / (N + 1)` in `[-1, 1]`. -/
theorem abs_integral_last_spin_mul_sub_le {K : Type*} {N : ℕ}
    {Q : Measure (K → Fin (N + 1) → ℤˣ)} [IsProbabilityMeasure Q]
    (hQ : ∀ π : Equiv.Perm (Fin (N + 1)), Q.map (fun σ k i => σ k (π i)) = Q)
    {D E : ℝ → ℝ} (hD : Measurable D) {C : ℝ} (hC : ∀ x, |D x| ≤ C)
    (hE : ∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) {η : ℝ}
    (hη : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1, |x - x'| ≤ 2 / (N + 1) →
      |D x - D x'| ≤ η ∧ |E x - E x'| ≤ η) (k k' : K) :
    |∫ σ, D overlap[N, fun i : Fin N => σ k i.castSucc, fun i : Fin N => σ k' i.castSucc] *
          (((σ k (Fin.last N) : ℤ) : ℝ) * ((σ k' (Fin.last N) : ℤ) : ℝ)) ∂Q -
      ∫ σ, E overlap[N, fun i : Fin N => σ k i.castSucc, fun i : Fin N => σ k' i.castSucc] ∂Q| ≤
        2 * η := by
  let r : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun σ τ =>
    overlap[N, fun i : Fin N => σ i.castSucc, fun i : Fin N => τ i.castSucc]
  let w : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun σ τ =>
    ((σ (Fin.last N) : ℤ) : ℝ) * ((τ (Fin.last N) : ℤ) : ℝ)
  have hw (σ τ) : |w σ τ| = 1 := by
    rw [abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one]
  have hr (σ τ : Fin (N + 1) → ℤˣ) : |r σ τ - overlap[N + 1, σ, τ]| ≤ 2 / (N + 1) :=
    abs_overlap_castSucc_sub_overlap_le σ τ
  -- the exact identity for the overlap of all `N + 1` spins
  have key : ∫ σ, D overlap[N + 1, σ k, σ k'] * w (σ k) (σ k') ∂Q =
      ∫ σ, E overlap[N + 1, σ k, σ k'] ∂Q :=
    (integral_mul_spin_mul_spin_eq_integral_mul_overlap hQ (D := fun R => D (R k k'))
      (by fun_prop) (fun R => hC _) k k' (Fin.last N)).trans
        (integral_congr_ae (ae_of_all _ fun σ => (hE _ (overlap_mem_Icc _ _)).symm))
  have e₁ := abs_integral_two_replicas_sub_le Q (g := fun σ τ => D (r σ τ) * w σ τ)
    (h := fun σ τ => D overlap[N + 1, σ, τ] * w σ τ) (fun σ τ => by
      rw [← sub_mul, abs_mul, hw, mul_one]
      exact (hη _ (overlap_mem_Icc _ _) _ (overlap_mem_Icc _ _) (hr σ τ)).1) k k'
  have e₂ := abs_integral_two_replicas_sub_le Q (g := fun σ τ => E overlap[N + 1, σ, τ])
    (h := fun σ τ => E (r σ τ)) (fun σ τ => (hη _ (overlap_mem_Icc _ _) _ (overlap_mem_Icc _ _)
      (by rw [abs_sub_comm]; exact hr σ τ)).2) k k'
  rw [key] at e₁
  calc _ ≤ _ := abs_sub_le _ (∫ σ, E overlap[N + 1, σ k, σ k'] ∂Q) _
    _ ≤ η + η := add_le_add e₁ e₂
    _ = 2 * η := by ring

/-- **In the limit the product of two last spins can be replaced by the overlap.** Let the joint
laws `Q i` of configurations with `N i + 1` spins be invariant under permutations of the sites, and
let `N i → ∞`. Then the difference of the averages of `D(R) z₁ z₂` and of `E(R)` tends to `0`, for
all bounded continuous `D` and `E` with `E x = D x * x` on `[-1, 1]`. -/
theorem tendsto_integral_last_spin_mul_sub {K ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) {Q : ∀ i, Measure (K → Fin (N i + 1) → ℤˣ)}
    [∀ i, IsProbabilityMeasure (Q i)]
    (hQ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), (Q i).map (fun σ k j => σ k (π j)) = Q i)
    (D E : ℝ →ᵇ ℝ) (hE : ∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) (k k' : K) :
    Tendsto (fun i => ∫ σ, D overlap[N i, fun j : Fin (N i) => σ k j.castSucc,
          fun j : Fin (N i) => σ k' j.castSucc] *
          (((σ k (Fin.last (N i)) : ℤ) : ℝ) * ((σ k' (Fin.last (N i)) : ℤ) : ℝ)) ∂Q i -
      ∫ σ, E overlap[N i, fun j : Fin (N i) => σ k j.castSucc,
          fun j : Fin (N i) => σ k' j.castSucc] ∂Q i) l (𝓝 0) := by
  have huc (G : ℝ →ᵇ ℝ) := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)
      |>.uniformContinuousOn_of_continuous G.continuous.continuousOn)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r₁, hr₁, h₁⟩ := huc D (ε / 4) (by positivity)
  obtain ⟨r₂, hr₂, h₂⟩ := huc E (ε / 4) (by positivity)
  have hN' : Tendsto (fun i => 2 / ((N i : ℝ) + 1)) l (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp ((tendsto_add_atTop_nat 1).comp hN)).congr
      fun i => by simp
  filter_upwards [hN'.eventually_lt_const (lt_min hr₁ hr₂)] with i hi
  rw [Real.dist_eq, sub_zero]
  refine (abs_integral_last_spin_mul_sub_le (hQ i) D.continuous.measurable D.norm_coe_le_norm hE
    (η := ε / 4) (fun x hx x' hx' hxx => ?_) k k').trans_lt (by linarith)
  have hxx' := hxx.trans_lt hi
  exact ⟨(h₁ x hx x' hx' (hxx'.trans_le (min_le_left _ _))).le,
    (h₂ x hx x' hx' (hxx'.trans_le (min_le_right _ _))).le⟩

/-- **The fresh spin is exchangeable with the old spins in the limit.** Suppose that the averages
over two replicas of the perturbed perceptron with `N i + 1` spins are close to those of the system
with `N i` spins and a new spin in its cavity field. Then in the second system the difference of
the averages of `D(R) z₁ z₂` and of `E(R)` tends to `0`, where `R` is the overlap of the old spins,
`z₁` and `z₂` are the new spins, and `E x = D x * x` on `[-1, 1]`. -/
theorem tendsto_integral_cavity_spin_mul_sub {ι : Type*} {l : Filter ι} {N M : ι → ℕ}
    (hN : Tendsto N l atTop) (hf : ∀ θ, Measurable (f θ)) {τ : ∀ i, Fin (M i) → Θ} {s s' : ι → ℝ}
    {y : ι → ℕ → ℝ} {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0))
    (h : ∀ i, ∀ (F : (Fin 2 → (Fin (N i) → ℤˣ) × ℤˣ) → ℝ) (A : ℝ), (∀ σ, |F σ| ≤ A) →
      |∫ z, ∫ σ, F σ ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted
          fun a : (Fin (N i) → ℤˣ) × ℤˣ => energy[N i + 1, f, τ i, s' i, y i, snoc[a], z])
            ∂(patternLaw[M i, N i + 1].prod tensorField[N i + 1]) -
        ∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted
          fun a : (Fin (N i) → ℤˣ) × ℤˣ => energy[N i, f, τ i, s i, y i, a.1, z] +
            ((a.2 : ℤ) : ℝ) * cavity[N i, f, τ i, a.1, z, t])
              ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1)
                ∂(patternLaw[M i, N i].prod tensorField[N i])| ≤ A * δ i)
    (D E : ℝ →ᵇ ℝ) (hE : ∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) :
    Tendsto (fun i => ∫ z, ∫ t, ∫ σ : Fin 2 → (Fin (N i) → ℤˣ) × ℤˣ,
          D overlap[N i, (σ 0).1, (σ 1).1] * ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))
          ∂(Measure.pi fun _ => Measure.count.tilted fun a : (Fin (N i) → ℤˣ) × ℤˣ =>
            energy[N i, f, τ i, s i, y i, a.1, z] +
              ((a.2 : ℤ) : ℝ) * cavity[N i, f, τ i, a.1, z, t])
          ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1)
            ∂(patternLaw[M i, N i].prod tensorField[N i]) -
      ∫ z, ∫ t, ∫ σ : Fin 2 → (Fin (N i) → ℤˣ) × ℤˣ, E overlap[N i, (σ 0).1, (σ 1).1]
          ∂(Measure.pi fun _ => Measure.count.tilted fun a : (Fin (N i) → ℤˣ) × ℤˣ =>
            energy[N i, f, τ i, s i, y i, a.1, z] +
              ((a.2 : ℤ) : ℝ) * cavity[N i, f, τ i, a.1, z, t])
          ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1)
            ∂(patternLaw[M i, N i].prod tensorField[N i])) l (𝓝 0) := by
  -- the law of the replicas in the system with `N i + 1` spins is symmetric
  let H (i) (z : disorder[M i, N i + 1]) (σ : Fin (N i + 1) → ℤˣ) : ℝ :=
    energy[N i + 1, f, τ i, s' i, y i, σ, z]
  have hsym (i) (π : Equiv.Perm (Fin (N i + 1))) : IdentDistrib (fun z σ => H i z (σ ∘ π)) (H i)
      (patternLaw[M i, N i + 1].prod tensorField[N i + 1])
        (patternLaw[M i, N i + 1].prod tensorField[N i + 1]) := by
    simpa only [H, Nat.cast_add, Nat.cast_one] using
      identDistrib_perturbedPerceptronEnergy_comp_perm (M := M i) (N := N i + 1)
        (fun a => hf (τ i a)) (s' i) (y i) π
  have hQp (i) := Measure.isProbabilityMeasure_bind_infinitePi_count_tilted (ι := ℕ)
    (hsym i 1).aemeasurable_snd
  have h1 := tendsto_integral_last_spin_mul_sub hN
    (fun i => (map_annealed_replicas_eq_of_identDistrib (hsym i) rfl).2) D E hE 0 1
  -- compare the two systems
  have hF {F : ∀ i, (Fin 2 → (Fin (N i) → ℤˣ) × ℤˣ) → ℝ} {A : ℝ} (hA : ∀ i σ, |F i σ| ≤ A) :=
    squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le (h i (F i) A (hA i)))
      (by simpa using hδ.const_mul A)
  have hF₁ := hF (F := fun i σ => D overlap[N i, (σ 0).1, (σ 1).1] *
    ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))) (A := ‖D‖) fun i σ => by
      simp only [abs_mul, abs_unit_intCast, mul_one]
      exact D.norm_coe_le_norm _
  have hF₂ := hF (F := fun i σ => E overlap[N i, (σ 0).1, (σ 1).1]) fun i σ => E.norm_coe_le_norm _
  have h2 := (h1.sub hF₁).add hF₂
  simp only [sub_zero, add_zero] at h2
  refine h2.congr fun i => ?_
  have e₁ := integral_replicas_perturbedPerceptron_snoc hf (τ i) (s' i) (y i) fun σ τ =>
    D overlap[N i, fun j : Fin (N i) => σ j.castSucc, fun j : Fin (N i) => τ j.castSucc] *
      (((σ (Fin.last (N i)) : ℤ) : ℝ) * ((τ (Fin.last (N i)) : ℤ) : ℝ))
  have e₂ := integral_replicas_perturbedPerceptron_snoc hf (τ i) (s' i) (y i) fun σ τ =>
    E overlap[N i, fun j : Fin (N i) => σ j.castSucc, fun j : Fin (N i) => τ j.castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at e₁ e₂
  rw [e₁, e₂]
  ring

end SpinGlasses

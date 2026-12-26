/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SpinExchangeability
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SpinIncrement

/-!
# The last spin of the perceptron is exchangeable with the others

Consider two replicas in a perturbed perceptron with `N + 1` spins. By symmetry, the product of
their last spins can be replaced by the overlap in averages with a function of the overlap. The
overlap of the first `N` spins differs from the full overlap by at most `2 / (N + 1)`, so the same
holds for it in the limit `N → ∞`. The comparison with the smaller system of `SpinIncrement.lean`
turns this into a statement about a fresh spin in its cavity field. It is the hypothesis on the
fresh spin in `FreshSpin.lean`.

## Main results

* `SpinGlasses.integral_replicas_perturbedPerceptron_snoc`: two replicas with the last spin written
  separately.
* `SpinGlasses.abs_integral_last_spin_mul_sub_le`: the replacement for finite `N`.
* `SpinGlasses.tendsto_integral_cosh_tilt_fresh_spin_sub`: the replacement for a fresh spin in its
  cavity field, in the limit.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, Eq. (7.17).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix BoundedContinuousFunction

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} {f : Θ → ℝ → ℝ}

/-- The disorder of the perceptron: the patterns and the tensors of the perturbation. -/
scoped macro "disorder[" M:term ", " N:term "]" : term =>
  `((Fin $M → Fin $N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin $N) → ℝ))

/-- The energy of `σ` in the perceptron with the patterns `z.1` and the perturbation `z.2`. -/
local notation "energy[" N ", " f ", " τ ", " s ", " y ", " σ ", " z "]" =>
  ∑ a, f (τ a) patternField[N, σ, Prod.fst z a] + perturbation[N, s, y, σ, Prod.snd z]

/-- The configuration with the spins `x.1` and one more spin `x.2` at the end. -/
local notation "snoc[" x "]" => Fin.snoc (α := fun _ => ℤˣ) (Prod.fst x) (Prod.snd x)

/-- The cavity field `N^{-1/2} ∑ a, f'(field a) t a` of the last spin. -/
local notation "cavity[" N ", " f ", " τ ", " σ ", " z ", " t "]" =>
  (√((N : ℕ) : ℝ))⁻¹ * ((fun b => deriv (f (τ b)) patternField[N, σ, Prod.fst z b]) ⬝ᵥ t)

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
private theorem abs_integral_two_replicas_sub_le {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Measure (ℕ → S)) [IsProbabilityMeasure Q] {g h : S → S → ℝ}
    {η : ℝ} (hgh : ∀ σ τ, |g σ τ - h σ τ| ≤ η) :
    |∫ σ, g (σ 0) (σ 1) ∂Q - ∫ σ, h (σ 0) (σ 1) ∂Q| ≤ η := by
  have hint (g : S → S → ℝ) : Integrable (fun σ : ℕ → S => g (σ 0) (σ 1)) Q := by
    have hg : Measurable (Function.uncurry g) := measurable_of_finite _
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : S × S => ‖g p.1 p.2‖).bddAbove
    exact .of_bound (hg.comp (f := fun σ : ℕ → S => (σ 0, σ 1))
      (by fun_prop)).aestronglyMeasurable B (ae_of_all _ fun σ => hB ⟨(σ 0, σ 1), rfl⟩)
  rw [← integral_sub (hint g) (hint h)]
  simpa using norm_integral_le_of_norm_le_const (μ := Q) (C := η)
    (f := fun σ => g (σ 0) (σ 1) - h (σ 0) (σ 1)) (ae_of_all _ fun σ => hgh (σ 0) (σ 1))

/-- **The last spin is exchangeable with the others.** In the perturbed perceptron with `N + 1`
spins, let `R` be the overlap of the first `N` spins of two replicas and let `z₁`, `z₂` be their
last spins. The averages of `D(R) z₁ z₂` and of `R D(R)` differ by at most `2 η`, if `η` bounds the
oscillation of `D` and of `x D(x)` over the distance `2 / (N + 1)` in `[-1, 1]`. -/
theorem abs_integral_last_spin_mul_sub_le {N M : ℕ} (hf : ∀ θ, Measurable (f θ))
    (τ : Fin M → Θ) (s : ℝ) (y : ℕ → ℝ) {D E : ℝ → ℝ} (hD : Measurable D) {C : ℝ}
      (hC : ∀ x, |D x| ≤ C)
    (hE : ∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) {η : ℝ}
    (hη : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1, |x - x'| ≤ 2 / (N + 1) →
      |D x - D x'| ≤ η ∧ |E x - E x'| ≤ η) :
    |∫ z, ∫ σ : Fin 2 → (Fin N → ℤˣ) × ℤˣ, D overlap[N, (σ 0).1, (σ 1).1] *
          ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ)) ∂(Measure.pi fun _ =>
            Measure.count.tilted fun a => energy[N + 1, f, τ, s, y, snoc[a], z])
          ∂(patternLaw[M, N + 1].prod tensorField[N + 1]) -
      ∫ z, ∫ σ : Fin 2 → (Fin N → ℤˣ) × ℤˣ, E overlap[N, (σ 0).1, (σ 1).1]
          ∂(Measure.pi fun _ => Measure.count.tilted fun a => energy[N + 1, f, τ, s, y, snoc[a], z])
          ∂(patternLaw[M, N + 1].prod tensorField[N + 1])| ≤ 2 * η := by
  let H : disorder[M, N + 1] →
    (Fin (N + 1) → ℤˣ) → ℝ := fun z σ => energy[N + 1, f, τ, s, y, σ, z]
  have hsym (π : Equiv.Perm (Fin (N + 1))) : IdentDistrib (fun z σ => H z (σ ∘ π)) H
      (patternLaw[M, N + 1].prod tensorField[N + 1])
        (patternLaw[M, N + 1].prod tensorField[N + 1]) := by
    simpa only [H, Nat.cast_add, Nat.cast_one] using
      identDistrib_perturbedPerceptronEnergy_comp_perm (M := M) (N := N + 1)
        (fun a => hf (τ a)) s y π
  set Q := (patternLaw[M, N + 1].prod tensorField[N + 1]).bind fun z =>
    Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N + 1) → ℤˣ =>
      energy[N + 1, f, τ, s, y, σ, z] with hQ
  have : IsProbabilityMeasure Q :=
    Measure.isProbabilityMeasure_bind_infinitePi_count_tilted (hsym 1).aemeasurable_snd
  -- the observables as functions of the replicas in the system with `N + 1` spins
  let r : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun σ τ =>
    overlap[N, fun i : Fin N => σ i.castSucc, fun i : Fin N => τ i.castSucc]
  let w : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun σ τ =>
    ((σ (Fin.last N) : ℤ) : ℝ) * ((τ (Fin.last N) : ℤ) : ℝ)
  have hw (σ τ) : |w σ τ| = 1 := by
    rw [abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one]
  have hr (σ τ : Fin (N + 1) → ℤˣ) : |r σ τ - overlap[N + 1, σ, τ]| ≤ 2 / (N + 1) :=
    abs_overlap_castSucc_sub_overlap_le σ τ
  have h₁ := integral_replicas_perturbedPerceptron_snoc hf τ s y fun σ τ =>
    D (r σ τ) * w σ τ
  have h₂ := integral_replicas_perturbedPerceptron_snoc hf τ s y fun σ τ => E (r σ τ)
  simp only [r, w, Fin.snoc_castSucc, Fin.snoc_last] at h₁ h₂
  rw [← h₁, ← h₂]
  -- the exact identity in the system with `N + 1` spins
  have key : ∫ σ, D overlap[N + 1, σ 0, σ 1] * w (σ 0) (σ 1) ∂Q =
      ∫ σ, E overlap[N + 1, σ 0, σ 1] ∂Q := by
    have h := integral_mul_spin_mul_spin_eq_integral_mul_overlap
      (map_annealed_replicas_eq_of_identDistrib hsym hQ).2 (D := fun R => D (R 0 1))
      (by fun_prop) (fun R => hC _) 0 1 (Fin.last N)
    exact h.trans (integral_congr_ae (ae_of_all _ fun σ => (hE _ (overlap_mem_Icc _ _)).symm))
  have e₁ := abs_integral_two_replicas_sub_le Q (g := fun σ τ => D (r σ τ) * w σ τ)
    (h := fun σ τ => D overlap[N + 1, σ, τ] * w σ τ) fun σ τ => by
      rw [← sub_mul, abs_mul, hw, mul_one]
      exact (hη _ (overlap_mem_Icc _ _) _ (overlap_mem_Icc _ _) (hr σ τ)).1
  have e₂ := abs_integral_two_replicas_sub_le Q (g := fun σ τ => E overlap[N + 1, σ, τ])
    (h := fun σ τ => E (r σ τ)) fun σ τ => (hη _ (overlap_mem_Icc _ _) _ (overlap_mem_Icc _ _)
      (by rw [abs_sub_comm]; exact hr σ τ)).2
  rw [key] at e₁
  calc _ ≤ _ := abs_sub_le _ (∫ σ, E overlap[N + 1, σ 0, σ 1] ∂Q) _
    _ ≤ η + η := add_le_add e₁ e₂
    _ = 2 * η := by ring

/-- **The fresh spin is exchangeable with the old spins in the limit.** -/
theorem tendsto_integral_cosh_tilt_fresh_spin_sub {ι : Type*} {l : Filter ι} {N M : ι → ℕ}
    (hN : Tendsto N l atTop) (hf : ∀ θ, Measurable (f θ)) {τ : ∀ i, Fin (M i) → Θ} {s s' : ι → ℝ}
      {y : ι → ℕ → ℝ}
    {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0))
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
    Tendsto (fun i => (∫ z, ∫ t, (∫ σ, Real.cosh cavity[N i, f, τ i, σ, z, t]
          ∂(Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
            energy[N i, f, τ i, s i, y i, σ, z]))⁻¹ ^ 2 *
        ∫ σ : Fin 2 → Fin (N i) → ℤˣ, D overlap[N i, σ 0, σ 1] *
          (Real.tanh cavity[N i, f, τ i, σ 0, z, t] * Real.tanh cavity[N i, f, τ i, σ 1, z, t]) *
            ∏ k, Real.cosh cavity[N i, f, τ i, σ k, z, t] ∂(Measure.pi fun _ =>
              Measure.count.tilted fun σ : Fin (N i) → ℤˣ => energy[N i, f, τ i, s i, y i, σ, z])
          ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1)
            ∂(patternLaw[M i, N i].prod tensorField[N i])) -
      ∫ z, ∫ t, (∫ σ, Real.cosh cavity[N i, f, τ i, σ, z, t]
          ∂(Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
            energy[N i, f, τ i, s i, y i, σ, z]))⁻¹ ^ 2 *
        ∫ σ : Fin 2 → Fin (N i) → ℤˣ, E overlap[N i, σ 0, σ 1] *
            ∏ k, Real.cosh cavity[N i, f, τ i, σ k, z, t] ∂(Measure.pi fun _ =>
              Measure.count.tilted fun σ : Fin (N i) → ℤˣ => energy[N i, f, τ i, s i, y i, σ, z])
          ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1)
            ∂(patternLaw[M i, N i].prod tensorField[N i])) l (𝓝 0) := by
  have hDb (x : ℝ) : |D x| ≤ ‖D‖ := D.norm_coe_le_norm x
  have hEb (x : ℝ) : |E x| ≤ ‖E‖ := E.norm_coe_le_norm x
  have huc (G : ℝ →ᵇ ℝ) := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)
      |>.uniformContinuousOn_of_continuous G.continuous.continuousOn)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r₁, hr₁, h₁⟩ := huc D (ε / 8) (by positivity)
  obtain ⟨r₂, hr₂, h₂⟩ := huc E (ε / 8) (by positivity)
  have hN' : Tendsto (fun i => 2 / ((N i : ℝ) + 1)) l (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp ((tendsto_add_atTop_nat 1).comp hN)).congr
      fun i => by simp
  have hδ' : Tendsto (fun i => (‖D‖ + ‖E‖) * δ i) l (𝓝 0) := by simpa using hδ.const_mul _
  filter_upwards [hN'.eventually_lt_const (lt_min hr₁ hr₂),
    hδ'.eventually_lt_const (half_pos hε)] with i hi hδi
  rw [Real.dist_eq, sub_zero]
  have hF₁ := h i (fun σ => D overlap[N i, (σ 0).1, (σ 1).1] *
    ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))) ‖D‖ fun σ => by
      have hw : |(((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ)| = 1 := by
        rw [abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one]
      rw [abs_mul, hw, mul_one]
      exact hDb _
  have hF₂ := h i (fun σ => E overlap[N i, (σ 0).1, (σ 1).1]) ‖E‖ fun σ => hEb _
  have hsys := abs_integral_last_spin_mul_sub_le hf (τ i) (s' i) (y i)
    D.continuous.measurable hDb hE (η := ε / 8) fun x hx x' hx' hxx => by
      have hxx' := hxx.trans_lt hi
      exact ⟨(h₁ x hx x' hx' (hxx'.trans_le (min_le_left _ _))).le,
        (h₂ x hx x' hx' (hxx'.trans_le (min_le_right _ _))).le⟩
  have e₁ (z : disorder[M i, N i])
      (t : Fin (M i) → ℝ) := integral_pi_count_tilted_units_mul
    (fun σ : Fin (N i) → ℤˣ => energy[N i, f, τ i, s i, y i, σ, z])
    (fun σ => cavity[N i, f, τ i, σ, z, t]) fun σ τ => D overlap[N i, σ, τ]
  have e₂ (z : disorder[M i, N i])
      (t : Fin (M i) → ℝ) := integral_pi_count_tilted_units
    (fun σ : Fin (N i) → ℤˣ => energy[N i, f, τ i, s i, y i, σ, z])
    (fun σ => cavity[N i, f, τ i, σ, z, t]) fun σ τ => E overlap[N i, σ, τ]
  simp only [e₁] at hF₁
  simp only [e₂] at hF₂
  rw [abs_sub_comm] at hF₁
  refine ((abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans
    (add_le_add hF₁ hsys)) hF₂)).trans_lt ?_
  linarith

end SpinGlasses

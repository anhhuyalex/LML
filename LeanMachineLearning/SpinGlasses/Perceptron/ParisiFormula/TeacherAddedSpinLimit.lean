/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.AddedSpinLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLinearEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The limit of the free energy of a new spin in the presence of a teacher

A new spin `ε = ±1` in a perceptron with a teacher has two energies. The first one is the tangent
`ψ(u) + ψ'(u) (ε - u)`. It comes from an additional energy `N ψ(u)` of the overlap `u` with the
teacher. The second one is a linear Gaussian energy with the slope `(ε - u) / √(1 - u²)`
(`TeacherSpinIncrement.lean`). If the overlap concentrates at a number `m`, then `u` can be replaced
by `m` (`TeacherLinearEnergy.lean`). The energy is then a constant plus the energy of an added spin
in an external field with `b = -m` (`AddedSpinLimit.lean`). In the limit the terms of the variances
and of the external field cancel. The increment of the mean free energy converges to
`log 2 + S + ψ(m)`, where `S` is the conjugate of the field functional at the magnetization `m` and
at the quantile path of the overlap.

## Main results

* `SpinGlasses.teacher_spin_energy_eq`: the energy at a constant overlap is a constant plus the
  energy of an added spin.
* `SpinGlasses.exists_forall_abs_teacher_spin_increment_sub_le`: the comparison of the new spin with
  an added spin in an external field, for one finite system.
* `SpinGlasses.exists_tendsto_stepPathConjugate_eq_of_teacher_spin`: the limit of the increment.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats the case without
  a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction Matrix NNReal Topology

namespace SpinGlasses

/-- **The energy of a new spin at a constant overlap `m` with the teacher.** For `ε = ±1` and
`m² < 1`, the sum of the tangent energy `A + A' (ε - m)`, of the linear energy with the slope
`(ε - m) / √(1 - m²)` and of the variance term is a constant plus the energy `-m g + ε (e + g)` of
a spin in the external field `e = A' - m c / (1 - m²)`, with the Gaussian field
`g = x / √(1 - m²)`. -/
theorem teacher_spin_energy_eq {m : ℝ} (hm : m ^ 2 < 1) (A A' c x : ℝ) (ε : ℤˣ) :
    A + A' * (((ε : ℤ) : ℝ) - m) + ((((ε : ℤ) : ℝ) - m) / √(1 - m ^ 2) * x +
        ((((ε : ℤ) : ℝ) - m) / √(1 - m ^ 2)) ^ 2 * c / 2) =
      A - m * A' + (1 + m ^ 2) * c / (2 * (1 - m ^ 2)) +
        (-m * ((√(1 - m ^ 2))⁻¹ * x) + ((ε : ℤ) : ℝ) *
          (A' - m * c / (1 - m ^ 2) + (√(1 - m ^ 2))⁻¹ * x)) := by
  have h0 : (1 - m ^ 2) ≠ 0 := (sub_pos.2 hm).ne'
  have h1 : (((ε : ℤ) : ℝ)) ^ 2 = 1 := by obtain rfl | rfl := Int.units_eq_one_or ε <;> simp
  rw [div_pow, Real.sq_sqrt (sub_pos.2 hm).le]
  field_simp
  linear_combination √(1 - m ^ 2) * c * h1

/-- The scalar product of two vectors with the same factor. -/
private theorem smul_dotProduct_smul_eq {K : Type*} [Fintype K] (c : ℝ) (x y : K → ℝ) :
    (c • x) ⬝ᵥ (c • y) = c ^ 2 * x ⬝ᵥ y := by
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- **A new spin in the presence of a teacher and an added spin in an external field.** Let the
overlap `R s` with the teacher and the number `m` be in `[-ρ, ρ]` for a number `ρ < 1`, and let `B`
be the energy of the new spin `ε` at the overlap `R s`, with the notation of
`exists_forall_abs_integral_teacher_linear_energy_sub_le`. Compare it with the energy
`-m v ⬝ᵥ t + ε (e + v ⬝ᵥ t)` of a spin in the external field `e = ψ' m - m c / (1 - m²)`, where `v`
is `y / √(n (1 - m²))`. The increment of the mean free energy is `log 2`, plus a constant, plus the
mean of `log ⟨cosh (e + v ⬝ᵥ t) exp (-m v ⬝ᵥ t)⟩`, and the mean averages over replicas agree. The
errors are at most a constant times `δ`, the root mean square of `R s - m` plus a term of the
order `n⁻¹`. -/
theorem exists_forall_abs_teacher_spin_increment_sub_le (r : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ C, 0 ≤ C ∧ ∀ (n : ℝ), 0 < n → ∀ (S K : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S]
      [MeasurableSingletonClass S] [Fintype K] {A : Type*} [MeasurableSpace A] (μ : Measure A)
      [IsProbabilityMeasure μ] (H : A → S → ℝ) (y : A → S → K → ℝ) (R : S → ℝ) (m : ℝ),
      (∀ s, Integrable (fun z => H z s) μ) → (∀ s, Measurable fun z => y z s) →
      (∀ z s, y z s ⬝ᵥ y z s ≤ r * n) → (∀ s, |R s| ≤ ρ) → |m| ≤ ρ → ∀ ψ ψ' : ℝ → ℝ,
      (∀ x, |x| ≤ ρ → (|ψ x| ≤ r ∧ |ψ' x| ≤ r) ∧ |ψ x - ψ m| ≤ r * |x - m| ∧
        |ψ' x - ψ' m| ≤ r * |x - m|) → ∀ c, |c| ≤ r → ∀ B : A × (K → ℝ) → S × ℤˣ → ℝ,
        (∀ p x, B p x = ψ (R x.1) + ψ' (R x.1) * (((x.2 : ℤ) : ℝ) - R x.1) +
          ((((x.2 : ℤ) : ℝ) - R x.1) / (√(n + 1) * √(1 - R x.1 ^ 2)) * (y p.1 x.1 ⬝ᵥ p.2) +
            n * ((1 - ((x.2 : ℤ) : ℝ) * R x.1) / (√(n + 1) * √(1 - R x.1 ^ 2))) ^ 2 * c / 2)) →
      ∀ v : A → S → K → ℝ, (∀ z s, v z s = ((√(1 - m ^ 2))⁻¹ * (√n)⁻¹) • y z s) →
      ∀ e, e = ψ' m - m * c / (1 - m ^ 2) →
      ∀ δ, δ = √(∫ z, ∫ s, (R s - m) ^ 2 ∂Measure.count.tilted (H z) ∂μ + n⁻¹ ^ 2) →
      |∫ z, ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H z x.1 + B (z, t) x))
            ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂μ -
          ∫ z, Real.log (∑ s, Real.exp (H z s)) ∂μ -
          (Real.log 2 + (ψ m - m * ψ' m + (1 + m ^ 2) * c / (2 * (1 - m ^ 2))) +
            ∫ z, ∫ t, Real.log (∫ s, Real.cosh (e + v z s ⬝ᵥ t) * Real.exp (-m * v z s ⬝ᵥ t)
              ∂Measure.count.tilted (H z)) ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂μ)| ≤
        C * δ ∧
      ∀ (J : Type*) [Fintype J] (F : (J → S × ℤˣ) → ℝ) (Q : ℝ), (∀ σ, |F σ| ≤ Q) →
        |∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : S × ℤˣ =>
              H z x.1 + B (z, t) x) ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂μ -
          ∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : S × ℤˣ =>
              H z x.1 + (-m * v z x.1 ⬝ᵥ t + ((x.2 : ℤ) : ℝ) * (e + v z x.1 ⬝ᵥ t)))
                ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂μ| ≤
            Q * (Fintype.card J * (2 * (C * δ))) := by
  obtain ⟨C, hC, h⟩ := exists_forall_abs_integral_teacher_linear_energy_sub_le r hρ
  refine ⟨C, hC, fun n hn S K _ _ _ _ _ A _ μ _ H y R m hH hy hyr hR hm ψ ψ' hψ c hc B hB v hv e he
    δ hδ => ?_⟩
  have hm1 : m ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (hm.trans_lt hρ)
  set C₀ := ψ m - m * ψ' m + (1 + m ^ 2) * c / (2 * (1 - m ^ 2))
  have hvt (z s) (t : K → ℝ) :
      v z s ⬝ᵥ t = (√(1 - m ^ 2))⁻¹ * ((√n)⁻¹ * y z s ⬝ᵥ t) := by
    rw [hv, smul_dotProduct, smul_eq_mul, mul_assoc]
  obtain ⟨h1, h2⟩ := h n hn S K μ H y R m hH hy hyr hR hm ψ ψ' hψ c hc B (fun p x =>
    -m * v p.1 x.1 ⬝ᵥ p.2 + ((x.2 : ℤ) : ℝ) * (e + v p.1 x.1 ⬝ᵥ p.2) + C₀) hB (fun p x => by
      rw [add_comm, teacher_spin_energy_eq hm1, he, hvt])
    δ hδ
  have hv2 (z s) : v z s ⬝ᵥ v z s ≤ (((√(1 - m ^ 2))⁻¹ * (√n)⁻¹) ^ 2 * (r * n)).toNNReal := by
    rw [hv, smul_dotProduct_smul_eq]
    exact (mul_le_mul_of_nonneg_left (hyr z s) (sq_nonneg _)).trans (Real.le_coe_toNNReal _)
  have h3 := integral_log_sum_exp_added_spin_sub (μ := μ) (H := fun z s => H z s + C₀)
    (fun s => (hH s).add (integrable_const _)) (fun s => by simp only [hv]; fun_prop) hv2 e (-m)
  simp only [← add_assoc, add_right_comm _ C₀,
    Finset.log_sum_exp_add_const _ Finset.univ_nonempty, Measure.tilted_add_const,
    integral_add (integrable_log_sum_exp hH) (integrable_const C₀), integral_const,
    probReal_univ, one_smul] at h3
  simp only [← add_assoc, Finset.log_sum_exp_add_const _ Finset.univ_nonempty,
    Measure.tilted_add_const] at h1 h2 ⊢
  refine ⟨?_, fun J _ F Q hF => ?_⟩
  · rw [abs_sub_comm] at h1
    refine (congrArg _ ?_).trans_le h1
    linear_combination h3
  · exact h2 J F Q hF

/-- The comparison of `exists_forall_abs_teacher_spin_increment_sub_le` along a sequence of systems
in which the overlap `u i` concentrates at `m`: the errors tend to `0`. -/
private theorem tendsto_teacher_spin_increment_sub {ι : Type*} {l : Filter ι} {n : ι → ℝ}
    (hn : Tendsto n l atTop) (hn0 : ∀ i, 0 < n i) {S A K : ι → Type} [∀ i, Fintype (S i)]
    [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, Fintype (K i)] {r ρ m : ℝ} (hρ : ρ < 1) (hm : |m| ≤ ρ)
    {u : ∀ i, S i → ℝ} (hu : ∀ i s, |u i s| ≤ ρ) {y : ∀ i, A i → S i → K i → ℝ}
    (hy : ∀ i s, Measurable fun z => y i z s) (hyr : ∀ i z s, y i z s ⬝ᵥ y i z s ≤ r * n i)
    {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)] {H : ∀ i, A i → S i → ℝ}
    (hH : ∀ i s, Integrable (fun z => H i z s) (μ i))
    (hconc : Tendsto (fun i => ∫ z, ∫ s, (u i s - m) ^ 2 ∂Measure.count.tilted (H i z) ∂μ i) l
      (𝓝 0)) (c : ℝ) {ψ ψ' : ℝ → ℝ} (hψ : ∀ x, |x| ≤ ρ → (|ψ x| ≤ r ∧ |ψ' x| ≤ r) ∧
      |ψ x - ψ m| ≤ r * |x - m| ∧ |ψ' x - ψ' m| ≤ r * |x - m|)
    {B : ∀ i, A i → (K i → ℝ) → S i × ℤˣ → ℝ}
    (hB : ∀ i z t x, B i z t x = ψ (u i x.1) + ψ' (u i x.1) * (((x.2 : ℤ) : ℝ) - u i x.1) +
      ((((x.2 : ℤ) : ℝ) - u i x.1) / (√(n i + 1) * √(1 - u i x.1 ^ 2)) * (y i z x.1 ⬝ᵥ t) +
        n i * ((1 - ((x.2 : ℤ) : ℝ) * u i x.1) / (√(n i + 1) * √(1 - u i x.1 ^ 2))) ^ 2 * c / 2))
    {v : ∀ i, A i → S i → K i → ℝ}
    (hv : ∀ i z s, v i z s = ((√(1 - m ^ 2))⁻¹ * (√(n i))⁻¹) • y i z s)
    {e : ℝ} (he : e = ψ' m - m * c / (1 - m ^ 2)) :
    Tendsto (fun i => ∫ z, ∫ t, Real.log (∑ x : S i × ℤˣ, Real.exp (H i z x.1 + B i z t x))
          ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i -
        ∫ z, Real.log (∑ s, Real.exp (H i z s)) ∂μ i -
        (Real.log 2 + (ψ m - m * ψ' m + (1 + m ^ 2) * c / (2 * (1 - m ^ 2))) +
          ∫ z, ∫ t, Real.log (∫ s, Real.cosh (e + v i z s ⬝ᵥ t) * Real.exp (-m * v i z s ⬝ᵥ t)
            ∂Measure.count.tilted (H i z)) ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i))
      l (𝓝 0) ∧
    ∀ (J : Type) [Fintype J] (F : ∀ i, (J → S i × ℤˣ) → ℝ) (Q : ℝ), (∀ i σ, |F i σ| ≤ Q) →
      Tendsto (fun i => ∫ z, ∫ t, ∫ σ, F i σ
            ∂(Measure.pi fun _ : J => Measure.count.tilted fun x => H i z x.1 + B i z t x)
            ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i -
          ∫ z, ∫ t, ∫ σ, F i σ ∂(Measure.pi fun _ : J => Measure.count.tilted fun x => H i z x.1 +
              (-m * v i z x.1 ⬝ᵥ t + ((x.2 : ℤ) : ℝ) * (e + v i z x.1 ⬝ᵥ t)))
            ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) l (𝓝 0) := by
  set r' := max r |c|
  have hrr : r ≤ r' := le_max_left _ _
  obtain ⟨C, -, hcomp⟩ := exists_forall_abs_teacher_spin_increment_sub_le.{0, 0, 0, 0} r' hρ
  have hcomp' (i) := hcomp (n i) (hn0 i) (S i) (K i) (μ i) (H i) (y i) (u i) m (hH i) (hy i)
    (fun z s => (hyr i z s).trans (mul_le_mul_of_nonneg_right hrr (hn0 i).le)) (hu i) hm ψ ψ'
    (fun x hx => ⟨⟨(hψ x hx).1.1.trans hrr, (hψ x hx).1.2.trans hrr⟩,
      (hψ x hx).2.1.trans (by gcongr), (hψ x hx).2.2.trans (by gcongr)⟩) c (le_max_right _ _)
    (fun p => B i p.1 p.2) (fun p => hB i p.1 p.2) (v i) (hv i) e he _ rfl
  have hδ : Tendsto (fun i => √(∫ z, ∫ s, (u i s - m) ^ 2 ∂Measure.count.tilted (H i z) ∂μ i +
      (n i)⁻¹ ^ 2)) l (𝓝 0) := by
    simpa only [comp_apply, add_zero, Real.sqrt_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] using (hconc.add ((tendsto_inv_atTop_zero.comp hn).pow 2)).sqrt
  exact ⟨squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le (hcomp' i).1)
    (by simpa using hδ.const_mul C), fun J _ F Q hF =>
      squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le ((hcomp' i).2 J (F i) Q (hF i)))
        (by simpa using
          (((hδ.const_mul C).const_mul 2).const_mul (Fintype.card J : ℝ)).const_mul Q)⟩

/-- **The limit of the free energy of a new spin in the presence of a teacher.** Consider finite
systems with integrable random energies `H i z s`, with numbers `u i s` (the overlap of the
configuration `s` with the teacher) in `[-ρ, ρ]` for a number `ρ < 1`, and with random vectors
`y i z s` with `‖y‖² ≤ r n i`, where `n i → ∞`. Let `t` be an independent standard Gaussian vector.
Give the pair `(s, ε)` with `ε = ±1` the energy `H + B`, where `B` is the energy of a new spin at
the overlap `u i s`. Let `ψ` and `ψ'` be bounded on `[-ρ, ρ]` and Lipschitz at `m`. Assume:

* `u i` concentrates at `m`: the mean of `⟨(u i - m)²⟩` for the energy `H i` tends to `0`;
* the laws of the arrays of the overlaps `R` and of the products `y s ⬝ᵥ y s' / (n (1 - m²))` of
  independent samples of the old system converge, the limit law of the overlaps has the
  Ghirlanda–Guerra identities, and in the limit the product is a nondecreasing function `a` of the
  overlap, with `0 ≤ a 0`;
* `c = ∫ R₁₂ a(R₁₂) - a(1) + m² (a(1) - ∫ a(R₁₂))`, the relation between the correction term and the
  covariances in the presence of a teacher;
* in the system with the new spin, the mean of `ε` converges to `m`, and for two replicas the
  difference of the means of `D(R₁₂) ε₁ ε₂` and of `E(R₁₂)` tends to `0`, for all bounded continuous
  `D` and `E` with `E x = D x * x` on `[-1, 1]`.

Then the conjugate of the field functional at the magnetization `m` and at the quantile path of the
overlap is a real number `S`, and the difference of the mean free energies with and without the new
spin converges to `log 2 + S + ψ m`. -/
theorem exists_tendsto_stepPathConjugate_eq_of_teacher_spin {ι : Type*} {l : Filter ι} [l.NeBot]
    {n : ι → ℝ} (hn : Tendsto n l atTop) (hn0 : ∀ i, 0 < n i) {S A K : ι → Type}
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSingletonClass (S i)] [∀ i, MeasurableSpace (A i)] [∀ i, Fintype (K i)]
    {R : ∀ i, S i → S i → ℝ} {r ρ m : ℝ} (hρ : ρ < 1) (hm : |m| ≤ ρ) {u : ∀ i, S i → ℝ}
    (hu : ∀ i s, |u i s| ≤ ρ) {y : ∀ i, A i → S i → K i → ℝ}
    (hy : ∀ i s, Measurable fun z => y i z s) (hyr : ∀ i z s, y i z s ⬝ᵥ y i z s ≤ r * n i)
    {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)] {H : ∀ i, A i → S i → ℝ}
    (hHm : ∀ i s, Measurable fun z => H i z s) (hH : ∀ i s, Integrable (fun z => H i z s) (μ i))
    (hconc : Tendsto (fun i => ∫ z, ∫ s, (u i s - m) ^ 2 ∂Measure.count.tilted (H i z) ∂μ i) l
      (𝓝 0))
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ i).bind fun z =>
      (Measure.infinitePi fun _ : ℕ => Measure.count.tilted (H i z)).map
        fun σ k k' => (R i (σ k) (σ k'), y i z (σ k) ⬝ᵥ y i z (σ k') / (n i * (1 - m ^ 2))))
    {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} (hlim : Tendsto Λ l (𝓝 Λ'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _))
    (hΛΓ : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ)
    {a : ℝ → ℝ} (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (haΛ : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
      (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1)
    {c : ℝ} (hc : c = ∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1 +
      m ^ 2 * (a 1 - ∫ R, a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ))))
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ x, |x| ≤ ρ → (|ψ x| ≤ r ∧ |ψ' x| ≤ r) ∧
      |ψ x - ψ m| ≤ r * |x - m| ∧ |ψ' x - ψ' m| ≤ r * |x - m|)
    {B : ∀ i, A i → (K i → ℝ) → S i × ℤˣ → ℝ}
    (hB : ∀ i z t x, B i z t x = ψ (u i x.1) + ψ' (u i x.1) * (((x.2 : ℤ) : ℝ) - u i x.1) +
      ((((x.2 : ℤ) : ℝ) - u i x.1) / (√(n i + 1) * √(1 - u i x.1 ^ 2)) * (y i z x.1 ⬝ᵥ t) +
        n i * ((1 - ((x.2 : ℤ) : ℝ) * u i x.1) / (√(n i + 1) * √(1 - u i x.1 ^ 2))) ^ 2 * c / 2))
    (hmean : Tendsto (fun i => ∫ z, ∫ t, ∫ x, ((x.2 : ℤ) : ℝ)
      ∂(Measure.count.tilted fun x : S i × ℤˣ => H i z x.1 + B i z t x)
      ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) l (𝓝 m))
    (hexch : ∀ D E : ℝ →ᵇ ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) →
      Tendsto (fun i => ∫ z, ∫ t, ∫ σ : Fin 2 → S i × ℤˣ, D (R i (σ 0).1 (σ 1).1) *
            ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))
          ∂(Measure.pi fun _ => Measure.count.tilted fun x => H i z x.1 + B i z t x)
          ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i -
        ∫ z, ∫ t, ∫ σ : Fin 2 → S i × ℤˣ, E (R i (σ 0).1 (σ 1).1)
          ∂(Measure.pi fun _ => Measure.count.tilted fun x => H i z x.1 + B i z t x)
          ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) l (𝓝 0))
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ s : ℝ, stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p = (s : EReal) ∧
      Tendsto (fun i => ∫ z, ∫ t, Real.log (∑ x : S i × ℤˣ, Real.exp (H i z x.1 + B i z t x))
          ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i -
        ∫ z, Real.log (∑ s, Real.exp (H i z s)) ∂μ i) l (𝓝 (Real.log 2 + s + ψ m)) := by
  have hm1 : m ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (hm.trans_lt hρ)
  have hm2 : 0 < 1 - m ^ 2 := sub_pos.2 hm1
  let v : ∀ i, A i → S i → K i → ℝ := fun i z s => ((√(1 - m ^ 2))⁻¹ * (√(n i))⁻¹) • y i z s
  have hvy (i z s s') : v i z s ⬝ᵥ v i z s' = y i z s ⬝ᵥ y i z s' / (n i * (1 - m ^ 2)) := by
    simp only [v, smul_dotProduct_smul_eq, mul_pow, inv_pow, Real.sq_sqrt hm2.le,
      Real.sq_sqrt (hn0 i).le]
    rw [← mul_inv, mul_comm (1 - m ^ 2), inv_mul_eq_div]
  have hVv (i z s) : v i z s ⬝ᵥ v i z s ≤ (r / (1 - m ^ 2)).toNNReal := by
    rw [hvy, ← div_div]
    exact (div_le_div_of_nonneg_right ((div_le_iff₀ (hn0 i)).2 (hyr i z s)) hm2.le).trans
      (Real.le_coe_toNNReal _)
  have hz (e : ℤˣ) : |((e : ℤ) : ℝ)| = 1 := by obtain rfl | rfl := Int.units_eq_one_or e <;> simp
  -- the comparison with an added spin
  obtain ⟨hfree, hrep⟩ := tendsto_teacher_spin_increment_sub hn hn0 hρ hm hu hy hyr hH hconc c hψ hB
    (v := v) (fun _ _ _ => rfl) rfl
  have hprob (i) (E : S i × ℤˣ → ℝ) : IsProbabilityMeasure (Measure.count.tilted E) :=
    isProbabilityMeasure_tilted .of_finite
  have hone (i) (E : S i × ℤˣ → ℝ) := integral_pi_eval (Measure.count.tilted E) ()
    (fun x : S i × ℤˣ => ((x.2 : ℤ) : ℝ)) StronglyMeasurable.of_discrete.aestronglyMeasurable
  obtain ⟨L, hL, hconj⟩ := exists_tendsto_stepPathConjugate_eq_of_added_spin
    (R := fun i _ => R i) (fun _ _ _ => measurable_const) (v := v) (μ := μ)
    (fun i s => (hy i s).fun_const_smul _) hVv hHm (fun i => by simp only [hvy, hΛ]) hlim hΓ hΛΓ
    ha ha0 haΛ (e := ψ' m - m * c / (1 - m ^ 2)) (b := -m) (m := m)
    ((abs_neg m).trans_le (hm.trans hρ.le)) (fun _ _ _ _ => rfl)
    (by
      have h := hmean.sub (hrep Unit (fun i σ => (((σ ()).2 : ℤ) : ℝ)) 1 fun i σ => (hz _).le)
      simp only [hone, sub_sub_cancel, sub_zero] at h
      exact h)
    (fun D E hDE => by
      have h := ((hexch D E hDE).sub (hrep (Fin 2) (fun i σ => D (R i (σ 0).1 (σ 1).1) *
        ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))) ‖D‖ fun i σ => by
          simp only [abs_mul, hz, mul_one]; exact D.norm_coe_le_norm _)).add
        (hrep (Fin 2) (fun i σ => E (R i (σ 0).1 (σ 1).1)) ‖E‖ fun i σ => E.norm_coe_le_norm _)
      simp only [sub_zero, add_zero] at h
      exact h.congr fun i => by ring) hp
  -- the terms of the variances and of the external field cancel
  have h := hfree.add (hL.const_add
    (Real.log 2 + (ψ m - m * ψ' m + (1 + m ^ 2) * c / (2 * (1 - m ^ 2)))))
  simp only [sub_add_cancel] at h
  refine ⟨_, hconj, ?_⟩
  convert h using 2
  rw [zero_add, hc]
  field_simp
  ring

end SpinGlasses

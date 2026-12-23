/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RotationIncrement
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.MeanSquareEnergyComparison
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplicaVariational
import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteSpaceParametric
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# An Ising spin coupled to a small rotation of Gaussian fields

A finite Gibbs measure with the energy `H` carries fields `b σ a`. Add one Ising spin `z` that
rotates all the fields by a small angle `θ` towards fresh independent Gaussian variables `t a`: the
new energy is `H σ + ∑ a, (f (cos θ * b σ a + sin θ * z * t a) - f (b σ a))`. This is the change of
the energy of a perceptron when one spin is added, with `θ = arctan (1 / √N)`.

If the number of fields is at most `r θ⁻²`, the new energy can be replaced by the linear one,
`H σ + z * w * ∑ a, f' (b σ a) * t a + c / 2` with `w` close to `θ`, in the mean free energy and in
the mean averages over replicas. The error is governed by the mean square of
`θ² ∑ a, (f'' (b σ a) - b σ a * f' (b σ a)) - c` for the Gibbs measure of `H`. In the linear energy
the spin can be summed out, which gives `log ⟨cosh (w ∑ a, f' (b σ a) * t a)⟩`.

This treats at one stroke the quadratic correction and the cubic remainder of the expansion, which
the paper removes one after the other.

## Main results

* `ProbabilityTheory.memLp_two_exp_dotProduct_and_integral_sq_eq`: the second moment of the
  exponential of a Gaussian linear form is `exp (2 ‖u‖²)`.
* `ProbabilityTheory.exists_forall_rotation_energy_sub_linear_le`: the comparison of the rotated and
  the linear energy, for any probability measure on a finite set and any signs.
* `ProbabilityTheory.exists_forall_ising_spin_rotation_le`: the comparison of the mean free energies
  and of the replica averages.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace ProbabilityTheory

/-- The exponential of a linear form of a standard Gaussian vector is square integrable, with the
second moment `exp (2 ‖u‖²)`. -/
theorem memLp_two_exp_dotProduct_and_integral_sq_eq {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    MemLp (fun t => Real.exp (u ⬝ᵥ t)) 2 (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∫ t, Real.exp (u ⬝ᵥ t) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
        Real.exp (2 * (u ⬝ᵥ u)) := by
  have h (t : ι → ℝ) : Real.exp (u ⬝ᵥ t) ^ 2 = Real.exp (((2 : ℝ) • u) ⬝ᵥ t) := by
    rw [← Real.exp_nsmul, smul_dotProduct, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  refine ⟨(memLp_two_iff_integrable_sq (by fun_prop)).2 ?_, ?_⟩
  · simpa only [h] using integrable_exp_dotProduct_gaussianReal ((2 : ℝ) • u)
  · simp only [h]
    refine (integral_exp_sum_mul_gaussianReal ((2 : ℝ) • u)).trans (congrArg Real.exp ?_)
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

variable {Θ : Type*} [Finite Θ] {f : Θ → ℝ → ℝ}

/-- **A small rotation and its linear approximation in mean square.** Let `G` be a probability
measure on a finite set, with fields `b x` and signs `z x`. Let `A` be the energy of the rotated
fields minus `c / 2`, and let `B` be the linear energy `z * w * ∑ a, f' (b a) * t a`. The second
moments of `exp A` and `exp B` are bounded, and `A - B` is small in mean square. The constants
depend only on `f` and on the bound `r` for `card ι * θ ^ 2`, `card ι * w ^ 2` and `|c|`. -/
theorem exists_forall_rotation_energy_sub_linear_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) (r : ℝ) : ∃ C K, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (X ι : Type*) [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype ι]
        (G : Measure X) [IsProbabilityMeasure G] (τ : ι → Θ) (b : X → ι → ℝ)
        (z : X → ℝ), (∀ x, z x ^ 2 = 1) →
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ w c : ℝ,
      Fintype.card ι * θ ^ 2 ≤ r → Fintype.card ι * w ^ 2 ≤ r → |c| ≤ r →
      ∀ A B : X → (ι → ℝ) → ℝ,
        (∀ x t, A x t = ∑ a, (f (τ a) (Real.cos θ * b x a + Real.sin θ * (z x * t a)) - f (τ a)
          (b x a)) -
          c / 2) → (∀ x t, B x t = z x * (w * ((fun a => deriv (f (τ a)) (b x a)) ⬝ᵥ t))) →
      (MemLp (fun p : X × (ι → ℝ) => A p.1 p.2 - B p.1 p.2) 2
          (G.prod (Measure.pi fun _ => gaussianReal 0 1)) ∧
        ∫ p : X × (ι → ℝ), (A p.1 p.2 - B p.1 p.2) ^ 2
          ∂(G.prod (Measure.pi fun _ => gaussianReal 0 1)) ≤
          C * (Fintype.card ι * θ ^ 4 + Fintype.card ι ^ 2 * θ ^ 6 +
            Fintype.card ι * (θ - w) ^ 2) +
          ∫ x, (θ ^ 2 * ∑ a, (deriv (deriv (f (τ a))) (b x a) - b x a * deriv (f (τ a)) (b x a)) -
            c) ^ 2 ∂G) ∧
      (MemLp (fun p : X × (ι → ℝ) => Real.exp (A p.1 p.2)) 2
          (G.prod (Measure.pi fun _ => gaussianReal 0 1)) ∧
        ∫ p : X × (ι → ℝ), Real.exp (A p.1 p.2) ^ 2
          ∂(G.prod (Measure.pi fun _ => gaussianReal 0 1)) ≤ K ^ 2) ∧
      (MemLp (fun p : X × (ι → ℝ) => Real.exp (B p.1 p.2)) 2
          (G.prod (Measure.pi fun _ => gaussianReal 0 1)) ∧
        ∫ p : X × (ι → ℝ), Real.exp (B p.1 p.2) ^ 2
          ∂(G.prod (Measure.pi fun _ => gaussianReal 0 1)) ≤ K ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_integral_exp_sum_rotation_sub_le hf hfc 2
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_integral_sq_sum_rotation_sub_le hf hfc
  obtain ⟨M, hM⟩ := Finite.exists_forall_forall_le (g := fun ϑ x => |f ϑ x|) fun ϑ =>
    (hfc ϑ).exists_bound_of_continuous (hf ϑ).continuous
  obtain ⟨D, hD⟩ := Finite.exists_forall_forall_le (g := fun ϑ x => |deriv (f ϑ) x|) fun ϑ =>
    (hfc ϑ).deriv.exists_bound_of_continuous ((hf ϑ).continuous_deriv (by norm_num))
  set K := Real.exp ((C₁ * r + r + 4 * (r * D ^ 2)) / 2) with hK
  refine ⟨C₂, K, hC₂, (Real.exp_pos _).le, fun X ι _ _ _ _ G _ τ b z hz θ hθ w c hθr hwr hcr A B hA'
    hB' => ?_⟩
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hcr
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1 with hγ
  have hAc (x) : Continuous (A x) := by
    rw [funext (hA' x)]
    have (a : ι) := (hf (τ a)).continuous
    fun_prop
  have hAb (x t) : A x t ≤ Fintype.card ι * (M + M) - c / 2 := by
    rw [hA']
    refine sub_le_sub_right ((le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (M + M) fun a _ =>
        (abs_sub _ _).trans (add_le_add (hM _ _) (hM _ _))).trans_eq (by simp; ring)))) _
  have hAB (x t) : A x t - B x t =
      ∑ a, (f (τ a) (Real.cos θ * b x a + Real.sin θ * (z x * t a)) - f (τ a) (b x a)) -
        (z x * (w * ((fun a => deriv (f (τ a)) (b x a)) ⬝ᵥ t)) + c / 2) := by
    rw [hA', hB']; ring
  have hKsq : K ^ 2 = Real.exp (C₁ * r + r + 4 * (r * D ^ 2)) := by
    rw [hK, ← Real.exp_nsmul]; congr 1; simp; ring
  have hGle {g : X → ℝ} {k : ℝ} (hg : ∀ x, g x ≤ k) : ∫ x, g x ∂G ≤ k :=
    (integral_mono .of_finite (integrable_const k) hg).trans_eq (by simp)
  have hrD : 0 ≤ r * D ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hd := memLp_prod_of_forall_section (G := G) (γ := γ) (p := 2)
      (F := fun x t => A x t - B x t) fun x => by
        simp only [hAB]; exact (h₂ θ hθ ι τ (b x) (z x) w c (hz x)).1
    refine ⟨hd, ?_⟩
    rw [integral_prod _ hd.integrable_sq]
    have h3 := integral_mono (μ := G) (f := fun x => ∫ t, (A x t - B x t) ^ 2 ∂γ) .of_finite
      .of_finite fun x => by simp only [hAB]; exact (h₂ θ hθ ι τ (b x) (z x) w c (hz x)).2
    rwa [integral_add (integrable_const _) .of_finite, integral_const, probReal_univ,
      one_smul] at h3
  · have hA := memLp_prod_of_forall_section (G := G) (γ := γ) (p := 2)
      (F := fun x t => Real.exp (A x t)) fun x =>
        .of_bound (hAc x).measurable.exp.aestronglyMeasurable
          (Real.exp (Fintype.card ι * (M + M) - c / 2)) (ae_of_all _ fun t => by
            rw [Real.norm_eq_abs, Real.abs_exp]
            exact Real.exp_le_exp.2 (hAb x t))
    refine ⟨hA, ?_⟩
    rw [integral_prod _ hA.integrable_sq, hKsq]
    refine hGle fun x => ?_
    have e (t : ι → ℝ) : Real.exp (A x t) ^ 2 = Real.exp (2 * ∑ a, (f (τ a) (Real.cos θ * b x a +
        Real.sin θ * (z x * t a)) - f (τ a) (b x a))) * Real.exp (-c) := by
      rw [hA', ← Real.exp_nsmul, ← Real.exp_add]; congr 1; simp; ring
    simp only [e]
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right (h₁ θ hθ ι τ (b x) _ (hz x)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hθr hC₁
    linarith [neg_abs_le c]
  · have hBu (x : X) (t : ι → ℝ) :
        B x t = ((z x * w) • fun a => deriv (f (τ a)) (b x a)) ⬝ᵥ t := by
      rw [hB', smul_dotProduct, smul_eq_mul, mul_assoc]
    have hBe (x : X) := memLp_two_exp_dotProduct_and_integral_sq_eq
      ((z x * w) • fun a => deriv (f (τ a)) (b x a))
    have hB := memLp_prod_of_forall_section (G := G) (γ := γ) (p := 2)
      (F := fun x t => Real.exp (B x t)) fun x => by simp only [hBu]; exact (hBe x).1
    refine ⟨hB, ?_⟩
    rw [integral_prod _ hB.integrable_sq, hKsq]
    refine hGle fun x => ?_
    simp only [hBu]
    refine (hBe x).2.trans_le (Real.exp_le_exp.2 ?_)
    have h1 : ((z x * w) • fun a => deriv (f (τ a)) (b x a)) ⬝ᵥ
        ((z x * w) • fun a => deriv (f (τ a)) (b x a)) ≤ Fintype.card ι * (w ^ 2 * D ^ 2) := by
      refine (Finset.sum_le_card_nsmul _ _ (w ^ 2 * D ^ 2) fun a _ => ?_).trans_eq (by simp)
      have := sq_le_sq' (abs_le.1 (hD (τ a) (b x a))).1
        (abs_le.1 (hD (τ a) (b x a))).2
      calc _ = w ^ 2 * deriv (f (τ a)) (b x a) ^ 2 * z x ^ 2 := by
            simp only [Pi.smul_apply, smul_eq_mul]; ring
        _ ≤ _ := by rw [hz, mul_one]; gcongr
    have h2 := mul_le_mul_of_nonneg_right hwr (sq_nonneg D)
    have h3 := mul_nonneg hC₁ hr0
    linarith

/-- **An added Ising spin that rotates the fields by a small angle** has, up to an error `C ε`, the
effect of the linear energy `z * w * ∑ a, f' (b σ a) * t a + c / 2`. The first part compares the
mean free energies. The second part compares the mean averages of an observable `|F| ≤ A` of
finitely many replicas. The constant `C` depends only on `f` and on the bound `r` for
`card ι * θ ^ 2`, `card ι * w ^ 2` and `|c|`. -/
theorem exists_forall_ising_spin_rotation_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) (r : ℝ) : ∃ C, 0 ≤ C ∧
      ∀ (S ι : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
        [Fintype ι] (τ : ι → Θ) (H : S → ℝ) (b : S → ι → ℝ), ∀ θ ∈ Icc (0 : ℝ) 1, ∀ w c : ℝ,
      Fintype.card ι * θ ^ 2 ≤ r → Fintype.card ι * w ^ 2 ≤ r → |c| ≤ r → ∀ ε, 0 ≤ ε →
      C * (Fintype.card ι * θ ^ 4 + Fintype.card ι ^ 2 * θ ^ 6 + Fintype.card ι * (θ - w) ^ 2) +
        ∫ σ, (θ ^ 2 * ∑ a, (deriv (deriv (f (τ a))) (b σ a) - b σ a * deriv (f (τ a)) (b σ a)) - c)
          ^ 2 ∂(Measure.count.tilted H) ≤ ε ^ 2 →
      |c / 2 + ∫ t, Real.log (∫ σ, Real.cosh (w * ((fun a => deriv (f (τ a)) (b σ a)) ⬝ᵥ t))
            ∂(Measure.count.tilted H)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) -
          ∫ t, Real.log (∫ x : S × ℤˣ, Real.exp (∑ a, (f (τ a) (Real.cos θ * b x.1 a +
            Real.sin θ * (((x.2 : ℤ) : ℝ) * t a)) - f (τ a) (b x.1 a)))
              ∂(Measure.count.tilted fun x : S × ℤˣ => H x.1))
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤ C * ε ∧
      ∀ (R : Type*) [Fintype R] (F : (R → S × ℤˣ) → ℝ) (A : ℝ), (∀ σ, |F σ| ≤ A) →
        |∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x : S × ℤˣ => H x.1 +
            ∑ a, (f (τ a) (Real.cos θ * b x.1 a + Real.sin θ * (((x.2 : ℤ) : ℝ) * t a)) - f (τ a)
              (b x.1 a))) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) -
          ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x : S × ℤˣ => H x.1 +
            ((x.2 : ℤ) : ℝ) * (w * ((fun a => deriv (f (τ a)) (b x.1 a)) ⬝ᵥ t)))
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤
                A * (Fintype.card R * (4 * (C * ε))) := by
  obtain ⟨C, K, hC, hK0, h₀⟩ := exists_forall_rotation_energy_sub_linear_le hf hfc r
  obtain ⟨M, hM⟩ := Finite.exists_forall_forall_le (g := fun ϑ x => |f ϑ x|) fun ϑ =>
    (hfc ϑ).exists_bound_of_continuous (hf ϑ).continuous
  refine ⟨C + 2 * K, by positivity, fun S ι _ _ _ _ _ τ H b θ hθ w c hθr hwr hcr ε hε h => ?_⟩
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1 with hγ
  set G := Measure.count.tilted fun x : S × ℤˣ => H x.1 with hG
  have hGp : IsProbabilityMeasure G := isProbabilityMeasure_tilted .of_finite
  let v : S → ι → ℝ := fun σ a => deriv (f (τ a)) (b σ a)
  let A₀ : S × ℤˣ → (ι → ℝ) → ℝ := fun x t =>
    ∑ a, (f (τ a) (Real.cos θ * b x.1 a + Real.sin θ * (((x.2 : ℤ) : ℝ) * t a)) - f (τ a) (b x.1 a))
  let A : S × ℤˣ → (ι → ℝ) → ℝ := fun x t => A₀ x t - c / 2
  let B : S × ℤˣ → (ι → ℝ) → ℝ := fun x t => ((x.2 : ℤ) : ℝ) * (w * (v x.1 ⬝ᵥ t))
  have hz (z : ℤˣ) : ((z : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num
  have hA₀c (x) : Continuous (A₀ x) := by
    refine continuous_finsetSum _ fun a _ => ?_
    have (a : ι) := (hf (τ a)).continuous
    fun_prop
  have hA₀b (x t) : |A₀ x t| ≤ Fintype.card ι * (M + M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (M + M)
      fun a _ => (abs_sub _ _).trans (add_le_add (hM _ _) (hM _ _))).trans_eq (by simp; ring))
  have hBc (x) : Continuous (B x) := by fun_prop
  obtain ⟨⟨hd, hdε⟩, ⟨hA, hAK⟩, hB, hBK⟩ := h₀ (S × ℤˣ) ι G τ (fun x => b x.1)
    (fun x => ((x.2 : ℤ) : ℝ)) (fun x => hz x.2) θ hθ w c hθr hwr hcr A B (fun x t => rfl)
      fun x t => rfl
  replace hdε := hdε.trans (le_trans (by
    rw [show G = Measure.count.tilted fun x : S × ℤˣ => H x.1 from rfl,
      integral_count_tilted_prod_units]
    simp only [add_self_div_two]
    gcongr
    linarith) h)
  have hcosh (t : ι → ℝ) : ∫ x, Real.exp (B x t) ∂G =
      ∫ σ, Real.cosh (w * (v σ ⬝ᵥ t)) ∂Measure.count.tilted H := by
    rw [hG, integral_count_tilted_prod_units]
    simp [B, Real.cosh_eq]
  have hKC : K ≤ C + 2 * K := by linarith
  have hKε : 1⁻¹ * (2 * K * ε) ≤ (C + 2 * K) * ε := by
    rw [inv_one, one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hε
  have hP : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
  have hB1 (t : ι → ℝ) : 1 ≤ ∫ x, Real.exp (B x t) ∂G := by
    rw [hcosh]
    exact (by simp : (1 : ℝ) = ∫ _, (1 : ℝ) ∂Measure.count.tilted H).le.trans
      (integral_mono .of_finite .of_finite fun σ => Real.one_le_cosh _)
  have hZA (t : ι → ℝ) : Real.log (∫ x, Real.exp (A x t) ∂G) =
      Real.log (∫ x, Real.exp (A₀ x t) ∂G) - c / 2 := by
    simp only [A, sub_eq_add_neg, Real.exp_add]
    rw [integral_mul_const, Real.log_mul (integral_exp_pos .of_finite).ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have hiA₀ : Integrable (fun t => Real.log (∫ x, Real.exp (A₀ x t) ∂G)) γ :=
    integrable_log_integral_exp_of_abs_le (E := fun t x => A₀ x t)
      (measurable_from_prod_countable_left fun x => (hA₀c x).measurable) fun t x => hA₀b x t
  constructor
  · have key := abs_integral_log_integral_exp_sub_le_of_integral_sq_le hK0 hε one_pos
      hd hA hB hdε hAK hBK (ae_of_all _ hB1) ?_
    · refine le_trans (le_of_eq (congrArg _ ?_)) (key.trans hKε)
      simp only [hZA, hcosh]
      rw [integral_sub hiA₀ (integrable_const _), integral_const, probReal_univ, one_smul]
      ring
    · simp only [hZA]
      exact hiA₀.sub (integrable_const _)
  · intro R _ F a hF
    have e1 (t : ι → ℝ) : G.tilted (fun x => A x t) =
        Measure.count.tilted fun x : S × ℤˣ => H x.1 + A₀ x t := by
      rw [hG, tilted_tilted .of_finite]
      exact (Measure.tilted_add_const _ (fun x : S × ℤˣ => H x.1 + A₀ x t) (-(c / 2))) ▸ congrArg _
        (funext fun x => by simp only [Pi.add_apply, A]; ring)
    have e2 (t : ι → ℝ) : G.tilted (fun x => B x t) =
        Measure.count.tilted fun x : S × ℤˣ => H x.1 + B x t := by
      rw [hG, tilted_tilted .of_finite]; rfl
    have key := abs_integral_integral_pi_tilted_sub_le_of_integral_sq_le (ι := R) (F := F)
      hK0 hε one_pos hd hA hB hdε hAK hBK (ae_of_all _ hB1)
      (Measurable.of_discrete.aestronglyMeasurable) hF ?_ ?_
    · have ha : 0 ≤ a := (abs_nonneg _).trans (hF fun _ => Classical.arbitrary _)
      simp only [e1, e2, inv_one, one_mul] at key
      refine key.trans ?_
      gcongr
    · simp only [e1]
      exact integrable_integral_pi_count_tilted_det
        (g := fun (x : S × ℤˣ) t => H x.1 + A₀ x t)
        (fun x => ((hA₀c x).measurable.const_add _).aemeasurable) F
    · simp only [e2]
      exact integrable_integral_pi_count_tilted_det
        (g := fun (x : S × ℤˣ) t => H x.1 + B x t)
        (fun x => ((hBc x).measurable.const_add _).aemeasurable) F

end ProbabilityTheory

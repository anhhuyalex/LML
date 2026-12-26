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
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.FiniteSpaceParametric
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

The angle may depend on the configuration and on the new spin. This is the case if the fields are
normalized by a function of the configuration, for example by the overlap with a teacher.

## Main results

* `ProbabilityTheory.memLp_two_exp_dotProduct_and_integral_sq_eq`: the second moment of the
  exponential of a Gaussian linear form is `exp (2 ‖u‖²)`.
* `ProbabilityTheory.exists_forall_rotation_energy_sub_linear_le`: the comparison of the rotated and
  the linear energy, for any probability measure on a finite set, any signs and any angles.
* `ProbabilityTheory.exists_forall_rotation_energy_le`: the comparison of the mean free energies and
  of the replica averages, if the angle depends on the configuration.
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
    rw [← Real.exp_nsmul, smul_dotProduct]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  refine ⟨(memLp_two_iff_integrable_sq (by fun_prop)).2 ?_, ?_⟩
  · simp only [h]
    exact integrable_exp_sum_mul_gaussianReal ((2 : ℝ) • u)
  · simp only [h]
    refine (integral_exp_sum_mul_gaussianReal ((2 : ℝ) • u)).trans (congrArg Real.exp ?_)
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- On a product with a finite probability space, bounds for the second moments of the sections
give a bound for the second moment on the product. -/
private theorem memLp_two_prod_and_integral_sq_le {X T : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace T] {G : Measure X} [IsProbabilityMeasure G]
    {γ : Measure T} [SFinite γ] {F : X → T → ℝ} {k : X → ℝ}
    (h : ∀ x, MemLp (F x) 2 γ ∧ ∫ t, F x t ^ 2 ∂γ ≤ k x) :
    MemLp (fun p : X × T => F p.1 p.2) 2 (G.prod γ) ∧
      ∫ p : X × T, F p.1 p.2 ^ 2 ∂(G.prod γ) ≤ ∫ x, k x ∂G := by
  have hm := memLp_prod_of_forall_section (G := G) fun x => (h x).1
  exact ⟨hm, (integral_prod _ hm.integrable_sq).trans_le
    (integral_mono .of_finite .of_finite fun x => (h x).2)⟩

/-- **Replica averages of two close random energies** `A` and `B` that are added to an energy `H` on
a finite set. -/
private theorem abs_integral_integral_pi_tilted_add_sub_le {X T R : Type*} [Finite X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace T] [Fintype R] {H : X → ℝ}
    {γ : Measure T} [IsProbabilityMeasure γ] {A B : X → T → ℝ} {K ε κ : ℝ} (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hκ : 0 < κ) (hAm : ∀ x, Measurable (A x)) (hBm : ∀ x, Measurable (B x))
    (hd : MemLp (fun p : X × T => A p.1 p.2 - B p.1 p.2) 2 ((Measure.count.tilted H).prod γ))
    (hA : MemLp (fun p : X × T => Real.exp (A p.1 p.2)) 2 ((Measure.count.tilted H).prod γ))
    (hB : MemLp (fun p : X × T => Real.exp (B p.1 p.2)) 2 ((Measure.count.tilted H).prod γ))
    (hdε : ∫ p : X × T, (A p.1 p.2 - B p.1 p.2) ^ 2 ∂(Measure.count.tilted H).prod γ ≤ ε ^ 2)
    (hAK : ∫ p : X × T, Real.exp (A p.1 p.2) ^ 2 ∂(Measure.count.tilted H).prod γ ≤ K ^ 2)
    (hBK : ∫ p : X × T, Real.exp (B p.1 p.2) ^ 2 ∂(Measure.count.tilted H).prod γ ≤ K ^ 2)
    (hBκ : ∀ t, κ ≤ ∫ x, Real.exp (B x t) ∂Measure.count.tilted H) {F : (R → X) → ℝ} {a : ℝ}
    (hF : ∀ σ, |F σ| ≤ a) :
    |∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x => H x + A x t) ∂γ -
      ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x => H x + B x t) ∂γ| ≤
      a * (Fintype.card R * (4 * (κ⁻¹ * (K * ε)))) := by
  have : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
  have e (E : X → T → ℝ) (t : T) : (Measure.count.tilted H).tilted (fun x => E x t) =
      Measure.count.tilted fun x => H x + E x t := tilted_tilted .of_finite _
  have hi {E : X → T → ℝ} (hE : ∀ x, Measurable (E x)) : Integrable (fun t => ∫ σ, F σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted fun x => H x + E x t)) γ :=
    integrable_integral_pi_count_tilted_det (g := fun x t => H x + E x t)
      (fun x => ((hE x).const_add _).aemeasurable) F
  have key := abs_integral_integral_pi_tilted_sub_le_of_integral_sq_le (ι := R) (F := F)
    hK hε hκ hd hA hB hdε hAK hBK (ae_of_all _ hBκ)
    Measurable.of_discrete.aestronglyMeasurable hF (by simpa only [e] using hi hAm)
    (by simpa only [e] using hi hBm)
  simpa only [e] using key

/-- The exponential of a continuous function bounded above is square integrable. -/
private theorem memLp_two_exp_of_continuous_of_le {ι : Type*} [Countable ι] {μ : Measure (ι → ℝ)}
    [IsFiniteMeasure μ] {g : (ι → ℝ) → ℝ} (hg : Continuous g) {k : ℝ} (hk : ∀ t, g t ≤ k) :
    MemLp (fun t => Real.exp (g t)) 2 μ :=
  .of_bound hg.measurable.exp.aestronglyMeasurable (Real.exp k) (ae_of_all _ fun t => by
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.2 (hk t))

private theorem smul_dotProduct_smul_self_le {ι : Type*} [Fintype ι] {u : ι → ℝ} {D : ℝ}
    (hu : ∀ a, |u a| ≤ D) (c : ℝ) :
    (c • u) ⬝ᵥ (c • u) ≤ Fintype.card ι * (c ^ 2 * D ^ 2) := by
  refine (Finset.sum_le_card_nsmul _ _ (c ^ 2 * D ^ 2) fun a _ => ?_).trans_eq (nsmul_eq_mul _ _)
  calc _ = c ^ 2 * u a ^ 2 := by simp only [Pi.smul_apply, smul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sq_le_sq' (abs_le.1 (hu a)).1 (abs_le.1 (hu a)).2) (sq_nonneg c)

variable {Θ : Type*} {f : Θ → ℝ → ℝ} {R D : ℝ}

/-- A sum of increments of functions bounded by `M` is at most `card ι * (M + M)`. -/
private theorem abs_sum_sub_le_card_mul {ι : Type*} [Fintype ι] {M : ℝ} (hM : ∀ ϑ x, ‖f ϑ x‖ ≤ M)
    (τ : ι → Θ) (u v : ι → ℝ) :
    |∑ a, (f (τ a) (u a) - f (τ a) (v a))| ≤ Fintype.card ι * (M + M) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (M + M) fun _ _ =>
    (abs_sub _ _).trans (add_le_add (hM _ _) (hM _ _))).trans_eq (nsmul_eq_mul _ _))

/-- **A small rotation and its linear approximation in mean square.** Let `G` be a probability
measure on a finite set, with fields `b x`, signs `z x` and angles `θ x`. Let `A` be the energy of
the rotated fields, and let `B` be the linear energy `z * w * ∑ a, f' (b a) * t a + c / 2`. The
angle, the slope `w` and the constant `c` may depend on the point `x`. The second moments of `exp A`
and `exp B` are bounded, and `A - B` is small in mean square. The constants depend only on the
family `f` and on the bound `r` for `card ι * θ ^ 2`, `card ι * w ^ 2` and `|c|`. -/
theorem exists_forall_rotation_energy_sub_linear_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (r : ℝ) : ∃ C K, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (X ι : Type*) [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype ι]
        (G : Measure X) [IsProbabilityMeasure G] (τ : ι → Θ) (b : X → ι → ℝ)
        (z θ w c : X → ℝ), (∀ x, z x ^ 2 = 1) → (∀ x, θ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, Fintype.card ι * θ x ^ 2 ≤ r) → (∀ x, Fintype.card ι * w x ^ 2 ≤ r) →
      (∀ x, |c x| ≤ r) → ∀ A B : X → (ι → ℝ) → ℝ,
        (∀ x t, A x t = ∑ a, (f (τ a) (Real.cos (θ x) * b x a + Real.sin (θ x) * (z x * t a)) -
          f (τ a) (b x a))) →
        (∀ x t, B x t = z x * (w x * ((fun a => deriv (f (τ a)) (b x a)) ⬝ᵥ t)) + c x / 2) →
      (MemLp (fun p : X × (ι → ℝ) => A p.1 p.2 - B p.1 p.2) 2
          (G.prod (Measure.pi fun _ => gaussianReal 0 1)) ∧
        ∫ p : X × (ι → ℝ), (A p.1 p.2 - B p.1 p.2) ^ 2
          ∂(G.prod (Measure.pi fun _ => gaussianReal 0 1)) ≤
          ∫ x, (C * (Fintype.card ι * θ x ^ 4 + Fintype.card ι ^ 2 * θ x ^ 6 +
            Fintype.card ι * (θ x - w x) ^ 2) +
          (θ x ^ 2 * ∑ a, (deriv (deriv (f (τ a))) (b x a) - b x a * deriv (f (τ a)) (b x a)) -
            c x) ^ 2) ∂G) ∧
      (MemLp (fun p : X × (ι → ℝ) => Real.exp (A p.1 p.2)) 2
          (G.prod (Measure.pi fun _ => gaussianReal 0 1)) ∧
        ∫ p : X × (ι → ℝ), Real.exp (A p.1 p.2) ^ 2
          ∂(G.prod (Measure.pi fun _ => gaussianReal 0 1)) ≤ K ^ 2) ∧
      (MemLp (fun p : X × (ι → ℝ) => Real.exp (B p.1 p.2)) 2
          (G.prod (Measure.pi fun _ => gaussianReal 0 1)) ∧
        ∫ p : X × (ι → ℝ), Real.exp (B p.1 p.2) ^ 2
          ∂(G.prod (Measure.pi fun _ => gaussianReal 0 1)) ≤ K ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_integral_exp_sum_rotation_sub_le hf hR hD 2
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_integral_sq_sum_rotation_sub_le hf hR hD
  obtain ⟨M, D, -, hM, hD, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  set K := Real.exp ((C₁ * r + r + 2 * (r * D ^ 2)) / 2) with hK
  refine ⟨C₂, K, hC₂, (Real.exp_pos _).le, fun X ι _ _ _ _ G _ τ b z θ w c hz hθ hθr hwr hcr A B
    hA' hB' => ?_⟩
  obtain ⟨x₀⟩ : Nonempty X := G.nonempty_of_neZero
  have hr0 : 0 ≤ r := (abs_nonneg _).trans (hcr x₀)
  have hKsq : K ^ 2 = Real.exp (C₁ * r + r + 2 * (r * D ^ 2)) := by
    rw [hK, ← Real.exp_nsmul]; congr 1; simp; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [hA', hB']
    exact memLp_two_prod_and_integral_sq_le (G := G)
      fun x => h₂ (θ x) (hθ x) ι τ (b x) (z x) (w x) (c x) (hz x)
  · have hAc (x) : Continuous (A x) := by
      rw [funext (hA' x)]
      have (a : ι) := (hf (τ a)).continuous
      fun_prop
    refine (memLp_two_prod_and_integral_sq_le (F := fun x t => Real.exp (A x t))
      (k := fun _ => K ^ 2) fun x => ⟨memLp_two_exp_of_continuous_of_le (hAc x)
        (k := Fintype.card ι * (M + M)) fun t => ?_, ?_⟩).imp_right fun h => h.trans_eq (by simp)
    · rw [hA']
      exact (le_abs_self _).trans (abs_sum_sub_le_card_mul hM _ _ _)
    · simp only [← Real.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, hA']
      refine (h₁ (θ x) (hθ x) ι τ (b x) _ (hz x)).trans
        ((Real.exp_le_exp.2 ?_).trans_eq hKsq.symm)
      linarith [mul_le_mul_of_nonneg_left (hθr x) hC₁, mul_nonneg hr0 (sq_nonneg D)]
  · refine (memLp_two_prod_and_integral_sq_le (F := fun x t => Real.exp (B x t))
      (k := fun _ => K ^ 2) fun x => ?_).imp_right fun h => h.trans_eq (by simp)
    have hBu (t : ι → ℝ) : Real.exp (B x t) = Real.exp (c x / 2) *
        Real.exp (((z x * w x) • fun a => deriv (f (τ a)) (b x a)) ⬝ᵥ t) := by
      rw [hB', add_comm, Real.exp_add]
      simp only [smul_dotProduct, smul_eq_mul, mul_assoc]
    simp only [hBu, mul_pow]
    refine (memLp_two_exp_dotProduct_and_integral_sq_eq _).imp (fun h => h.const_mul _) fun h => ?_
    rw [integral_const_mul, h, hKsq]
    refine (congrArg (· * _) (Real.exp_nsmul _ 2)).symm.trans_le
      ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.2 ?_))
    have h1 := smul_dotProduct_smul_self_le (fun a => hD (τ a) (b x a)) (z x * w x)
    rw [mul_pow, hz, one_mul] at h1
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_right (hwr x) (sq_nonneg D), mul_nonneg hC₁ hr0,
      le_abs_self (c x), hcr x]

/-- **The linear approximation of a small rotation in a Gibbs measure.** Let `H` be an energy on a
finite set `X`, with fields `b x`, signs `z x` and angles `θ x`. Up to an error `C ε / κ`, the
energy of the rotated fields has the effect of the linear energy
`z * w * ∑ a, f' (b a) * t a + c / 2`, where `κ` is a lower bound of the partition function of the
linear energy. The first part compares the mean free energies. The second part compares the mean
averages of an observable `|F| ≤ K` of finitely many replicas. The angle, the slope `w` and the
constant `c` may depend on the point `x`. The constant `C` depends only on the family `f` and on the
bound `r` for `card ι * θ ^ 2`, `card ι * w ^ 2` and `|c|`. -/
theorem exists_forall_rotation_energy_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (r : ℝ) : ∃ C, 0 ≤ C ∧
      ∀ (X ι : Type*) [Finite X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [Fintype ι] (H : X → ℝ) (τ : ι → Θ) (b : X → ι → ℝ) (z θ w c : X → ℝ),
      (∀ x, z x ^ 2 = 1) → (∀ x, θ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, Fintype.card ι * θ x ^ 2 ≤ r) → (∀ x, Fintype.card ι * w x ^ 2 ≤ r) →
      (∀ x, |c x| ≤ r) → ∀ A B : X → (ι → ℝ) → ℝ,
        (∀ x t, A x t = ∑ a, (f (τ a) (Real.cos (θ x) * b x a + Real.sin (θ x) * (z x * t a)) -
          f (τ a) (b x a))) →
        (∀ x t, B x t = z x * (w x * ((fun a => deriv (f (τ a)) (b x a)) ⬝ᵥ t)) + c x / 2) →
      ∀ ε κ, 0 ≤ ε → 0 < κ → (∀ t, κ ≤ ∫ x, Real.exp (B x t) ∂Measure.count.tilted H) →
      ∫ x, (C * (Fintype.card ι * θ x ^ 4 + Fintype.card ι ^ 2 * θ x ^ 6 +
          Fintype.card ι * (θ x - w x) ^ 2) +
        (θ x ^ 2 * ∑ a, (deriv (deriv (f (τ a))) (b x a) - b x a * deriv (f (τ a)) (b x a)) -
          c x) ^ 2) ∂Measure.count.tilted H ≤ ε ^ 2 →
      |∫ t, Real.log (∫ x, Real.exp (B x t) ∂(Measure.count.tilted H))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1) -
          ∫ t, Real.log (∫ x, Real.exp (A x t) ∂(Measure.count.tilted H))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤ κ⁻¹ * (C * ε) ∧
      ∀ (R : Type*) [Fintype R] (F : (R → X) → ℝ) (K : ℝ), (∀ σ, |F σ| ≤ K) →
        |∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x => H x + A x t)
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1) -
          ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x => H x + B x t)
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤
                K * (Fintype.card R * (4 * (κ⁻¹ * (C * ε)))) := by
  obtain ⟨C, K, hC, hK0, h₀⟩ := exists_forall_rotation_energy_sub_linear_le hf hR hD r
  obtain ⟨M, -, -, hM, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  refine ⟨C + 2 * K, by positivity, fun X ι _ _ _ _ _ H τ b z θ w c hz hθ hθr hwr hcr A B hA' hB'
    ε κ hε hκ hBκ h => ?_⟩
  have hGp : IsProbabilityMeasure (Measure.count.tilted H) :=
    isProbabilityMeasure_tilted .of_finite
  have hAm (x) : Measurable (A x) := by
    rw [funext (hA' x)]
    have (a : ι) := (hf (τ a)).continuous.measurable
    fun_prop
  have hBm (x) : Measurable (B x) := by
    rw [funext (hB' x)]
    fun_prop
  have hAb (x t) : |A x t| ≤ Fintype.card ι * (M + M) := by
    rw [hA']
    exact abs_sum_sub_le_card_mul hM _ _ _
  obtain ⟨⟨hd, hdε⟩, ⟨hA, hAK⟩, hB, hBK⟩ := h₀ X ι (Measure.count.tilted H) τ b z θ w c hz hθ hθr
    hwr hcr A B hA' hB'
  replace hdε := hdε.trans (le_trans (integral_mono .of_finite .of_finite fun x => by
    dsimp only
    gcongr
    linarith) h)
  constructor
  · refine (abs_integral_log_integral_exp_sub_le_of_integral_sq_le hK0 hε hκ hd hA hB hdε hAK hBK
      (ae_of_all _ hBκ) (integrable_log_integral_exp_of_abs_le (E := fun t x => A x t)
        (measurable_from_prod_countable_left hAm) fun t x => hAb x t)).trans ?_
    gcongr
    linarith
  · intro R _ F a hF
    have ha : 0 ≤ a := (abs_nonneg _).trans (hF fun _ => Classical.arbitrary _)
    refine (abs_integral_integral_pi_tilted_add_sub_le hK0 hε hκ hAm hBm hd hA hB hdε hAK hBK hBκ
      hF).trans ?_
    gcongr
    linarith

private theorem one_le_integral_cosh_count_tilted {S : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (H g : S → ℝ) :
    1 ≤ ∫ σ, Real.cosh (g σ) ∂Measure.count.tilted H := by
  have : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
  exact (by simp : (1 : ℝ) = ∫ _, (1 : ℝ) ∂Measure.count.tilted H).le.trans
    (integral_mono .of_finite .of_finite fun σ => Real.one_le_cosh _)

/-- The free energy of an Ising spin in a Gaussian field that depends on the configuration is
integrable. -/
private theorem integrable_log_integral_cosh_mul_dotProduct {S ι : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype ι] (H : S → ℝ) (v : S → ι → ℝ)
    (w : ℝ) : Integrable (fun t => Real.log (∫ σ, Real.cosh (w * (v σ ⬝ᵥ t))
      ∂Measure.count.tilted H)) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have := Fintype.ofFinite S
  have hE (x : S × ℤˣ) := (memLp_two_exp_dotProduct_and_integral_sq_eq
    ((((x.2 : ℤ) : ℝ) * w) • v x.1)).1
  simp only [smul_dotProduct, smul_eq_mul, mul_assoc] at hE
  have : IsProbabilityMeasure (Measure.count.tilted fun x : S × ℤˣ => H x.1) :=
    isProbabilityMeasure_tilted .of_finite
  have hch (t : ι → ℝ) := integral_exp_mul_count_tilted_prod_units H fun σ => w * (v σ ⬝ᵥ t)
  simpa only [hch] using
    integrable_log_integral_exp_of_ae_le (G := Measure.count.tilted fun x : S × ℤˣ => H x.1)
      (B := fun x t => ((x.2 : ℤ) : ℝ) * (w * (v x.1 ⬝ᵥ t))) one_pos
      ((memLp_prod_of_forall_section hE).integrable (by norm_num)) (ae_of_all _ fun t =>
        (one_le_integral_cosh_count_tilted H _).trans_eq (hch t).symm)

/-- **An added Ising spin that rotates the fields by a small angle** has, up to an error `C ε`, the
effect of the linear energy `z * w * ∑ a, f' (b σ a) * t a + c / 2`. The first part compares the
mean free energies. The second part compares the mean averages of an observable `|F| ≤ A` of
finitely many replicas. The constant `C` depends only on the family `f` and on the bound `r` for
`card ι * θ ^ 2`, `card ι * w ^ 2` and `|c|`. -/
theorem exists_forall_ising_spin_rotation_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (r : ℝ) : ∃ C, 0 ≤ C ∧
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
  obtain ⟨C, hC, h₀⟩ := exists_forall_rotation_energy_le hf hR hD r
  refine ⟨max C (Real.exp (r / 2) * C), by positivity, fun S ι _ _ _ _ _ τ H b θ hθ w c hθr hwr hcr
    ε hε h => ?_⟩
  let v : S → ι → ℝ := fun σ a => deriv (f (τ a)) (b σ a)
  have hz (z : ℤˣ) : ((z : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num
  have hP : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
  have hcosh (t : ι → ℝ) : ∫ x : S × ℤˣ, Real.exp (((x.2 : ℤ) : ℝ) * (w * (v x.1 ⬝ᵥ t)) + c / 2)
      ∂(Measure.count.tilted fun x : S × ℤˣ => H x.1) =
      Real.exp (c / 2) * ∫ σ, Real.cosh (w * (v σ ⬝ᵥ t)) ∂Measure.count.tilted H := by
    simp only [add_comm _ (c / 2), Real.exp_add]
    rw [integral_const_mul, ← integral_exp_mul_count_tilted_prod_units]
  have h1 (t : ι → ℝ) := one_le_integral_cosh_count_tilted H fun σ => w * (v σ ⬝ᵥ t)
  have hi := integrable_log_integral_cosh_mul_dotProduct H v w
  have hκ : (Real.exp (c / 2))⁻¹ * (C * ε) ≤ max C (Real.exp (r / 2) * C) * ε := by
    rw [← mul_assoc, ← Real.exp_neg]
    gcongr
    refine le_trans ?_ (le_max_right _ _)
    gcongr
    linarith [neg_abs_le c]
  obtain ⟨key₁, key₂⟩ := h₀ (S × ℤˣ) ι (fun x => H x.1) τ (fun x => b x.1)
    (fun x => ((x.2 : ℤ) : ℝ)) (fun _ => θ) (fun _ => w) (fun _ => c) (fun x => hz x.2)
    (fun _ => hθ) (fun _ => hθr) (fun _ => hwr) (fun _ => hcr) _ _ (fun _ _ => rfl)
    (fun _ _ => rfl) ε _ hε (Real.exp_pos (c / 2)) (fun t => by
      rw [hcosh]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (h1 t)) (le_trans (by
        rw [integral_count_tilted_prod_units]
        simp only [add_self_div_two]
        rw [integral_add (integrable_const _) .of_finite, integral_const, probReal_univ, one_smul]
        gcongr
        exact le_max_left _ _) h)
  refine ⟨(le_of_eq_of_le (congrArg _ (congrArg (· - _) ?_)) key₁).trans hκ, fun R _ F A hF => ?_⟩
  · have h2 (t : ι → ℝ) : Real.log (∫ x : S × ℤˣ, Real.exp (((x.2 : ℤ) : ℝ) *
        (w * (v x.1 ⬝ᵥ t)) + c / 2) ∂(Measure.count.tilted fun x : S × ℤˣ => H x.1)) =
        c / 2 + Real.log (∫ σ, Real.cosh (w * (v σ ⬝ᵥ t)) ∂Measure.count.tilted H) := by
      rw [hcosh, Real.log_mul (Real.exp_pos _).ne' (zero_lt_one.trans_le (h1 t)).ne', Real.log_exp]
    simp only [v] at h2
    simp only [h2]
    rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  · have hA : 0 ≤ A := (abs_nonneg _).trans (hF fun _ => Classical.arbitrary _)
    refine le_trans (le_of_eq ?_) ((key₂ R F A hF).trans (by gcongr))
    simp only [← add_assoc, Measure.tilted_add_const]

end ProbabilityTheory

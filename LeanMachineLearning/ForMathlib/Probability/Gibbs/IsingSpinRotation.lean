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

/-- **Mean free energies of two close random energies** on a finite probability space: the energy
`A` is bounded, and `A - c` is close to `B` in mean square. -/
private theorem abs_const_add_integral_log_sub_le {X T : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace T] {G : Measure X} [IsProbabilityMeasure G]
    {γ : Measure T} [IsProbabilityMeasure γ] {A B : X → T → ℝ} {c M K ε : ℝ} (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hAm : ∀ x, Measurable (A x)) (hAb : ∀ x t, |A x t| ≤ M)
    (hd : MemLp (fun p : X × T => A p.1 p.2 - c - B p.1 p.2) 2 (G.prod γ))
    (hA : MemLp (fun p : X × T => Real.exp (A p.1 p.2 - c)) 2 (G.prod γ))
    (hB : MemLp (fun p : X × T => Real.exp (B p.1 p.2)) 2 (G.prod γ))
    (hdε : ∫ p : X × T, (A p.1 p.2 - c - B p.1 p.2) ^ 2 ∂G.prod γ ≤ ε ^ 2)
    (hAK : ∫ p : X × T, Real.exp (A p.1 p.2 - c) ^ 2 ∂G.prod γ ≤ K ^ 2)
    (hBK : ∫ p : X × T, Real.exp (B p.1 p.2) ^ 2 ∂G.prod γ ≤ K ^ 2)
    (hB1 : ∀ t, 1 ≤ ∫ x, Real.exp (B x t) ∂G) :
    |c + ∫ t, Real.log (∫ x, Real.exp (B x t) ∂G) ∂γ -
      ∫ t, Real.log (∫ x, Real.exp (A x t) ∂G) ∂γ| ≤ 2 * K * ε := by
  have hZ (t : T) : Real.log (∫ x, Real.exp (A x t - c) ∂G) =
      Real.log (∫ x, Real.exp (A x t) ∂G) - c := by
    simp only [sub_eq_add_neg, Real.exp_add]
    rw [integral_mul_const, Real.log_mul (integral_exp_pos .of_finite).ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have hi : Integrable (fun t => Real.log (∫ x, Real.exp (A x t) ∂G)) γ :=
    integrable_log_integral_exp_of_abs_le (E := fun t x => A x t)
      (measurable_from_prod_countable_left hAm) fun t x => hAb x t
  have hi' : Integrable (fun t => Real.log (∫ x, Real.exp (A x t) ∂G) - c) γ :=
    hi.sub (integrable_const c)
  have key := abs_integral_log_integral_exp_sub_le_of_integral_sq_le (A := fun x t => A x t - c)
    hK hε one_pos hd hA hB hdε hAK hBK (ae_of_all _ hB1)
    (by simpa only [hZ] using hi')
  simp only [hZ] at key
  rw [integral_sub hi (integrable_const _), integral_const] at key
  simp only [probReal_univ, one_smul, inv_one, one_mul] at key
  refine le_of_eq_of_le (congrArg _ ?_) key
  ring

/-- **Replica averages of two close random energies** added to an energy `H` on a finite set, in
the setting of `abs_const_add_integral_log_sub_le`. -/
private theorem abs_integral_integral_pi_tilted_add_sub_le {X T R : Type*} [Finite X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace T] [Fintype R] {H : X → ℝ}
    {γ : Measure T} [IsProbabilityMeasure γ] {A B : X → T → ℝ} {c K ε : ℝ} (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hAm : ∀ x, Measurable (A x)) (hBm : ∀ x, Measurable (B x))
    (hd : MemLp (fun p : X × T => A p.1 p.2 - c - B p.1 p.2) 2
      ((Measure.count.tilted H).prod γ))
    (hA : MemLp (fun p : X × T => Real.exp (A p.1 p.2 - c)) 2 ((Measure.count.tilted H).prod γ))
    (hB : MemLp (fun p : X × T => Real.exp (B p.1 p.2)) 2 ((Measure.count.tilted H).prod γ))
    (hdε : ∫ p : X × T, (A p.1 p.2 - c - B p.1 p.2) ^ 2 ∂(Measure.count.tilted H).prod γ ≤ ε ^ 2)
    (hAK : ∫ p : X × T, Real.exp (A p.1 p.2 - c) ^ 2 ∂(Measure.count.tilted H).prod γ ≤ K ^ 2)
    (hBK : ∫ p : X × T, Real.exp (B p.1 p.2) ^ 2 ∂(Measure.count.tilted H).prod γ ≤ K ^ 2)
    (hB1 : ∀ t, 1 ≤ ∫ x, Real.exp (B x t) ∂Measure.count.tilted H) {F : (R → X) → ℝ} {a : ℝ}
    (hF : ∀ σ, |F σ| ≤ a) :
    |∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x => H x + A x t) ∂γ -
      ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x => H x + B x t) ∂γ| ≤
      a * (Fintype.card R * (4 * (K * ε))) := by
  have : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
  have e1 (t : T) : (Measure.count.tilted H).tilted (fun x => A x t - c) =
      Measure.count.tilted fun x => H x + A x t := by
    rw [tilted_tilted .of_finite, ← Measure.tilted_add_const _ (fun x => H x + A x t) (-c)]
    exact congrArg _ (funext fun x => (add_sub_assoc _ _ _).symm)
  have e2 (t : T) : (Measure.count.tilted H).tilted (fun x => B x t) =
      Measure.count.tilted fun x => H x + B x t := tilted_tilted .of_finite _
  have hi {E : X → T → ℝ} (hE : ∀ x, Measurable (E x)) : Integrable (fun t => ∫ σ, F σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted fun x => H x + E x t)) γ :=
    integrable_integral_pi_count_tilted_det (g := fun x t => H x + E x t)
      (fun x => ((hE x).const_add _).aemeasurable) F
  have key := abs_integral_integral_pi_tilted_sub_le_of_integral_sq_le (ι := R) (F := F)
    (A := fun x t => A x t - c) hK hε one_pos hd hA hB hdε hAK hBK (ae_of_all _ hB1)
    Measurable.of_discrete.aestronglyMeasurable hF (by simpa only [e1] using hi hAm)
    (by simpa only [e2] using hi hBm)
  simpa only [e1, e2, inv_one, one_mul] using key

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

variable {Θ : Type*} [Finite Θ] {f : Θ → ℝ → ℝ}

omit [Finite Θ] in
/-- A sum of increments of functions bounded by `M` is at most `card ι * (M + M)`. -/
private theorem abs_sum_sub_le_card_mul {ι : Type*} [Fintype ι] {M : ℝ} (hM : ∀ ϑ x, ‖f ϑ x‖ ≤ M)
    (τ : ι → Θ) (u v : ι → ℝ) :
    |∑ a, (f (τ a) (u a) - f (τ a) (v a))| ≤ Fintype.card ι * (M + M) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (M + M) fun _ _ =>
    (abs_sub _ _).trans (add_le_add (hM _ _) (hM _ _))).trans_eq (nsmul_eq_mul _ _))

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
  obtain ⟨M, hM⟩ := HasCompactSupport.exists_forall_norm_le hfc fun ϑ => (hf ϑ).continuous
  obtain ⟨D, hD⟩ := HasCompactSupport.exists_forall_norm_le (fun ϑ => (hfc ϑ).deriv)
    fun ϑ => (hf ϑ).continuous_deriv (by norm_num)
  set K := Real.exp ((C₁ * r + r + 4 * (r * D ^ 2)) / 2) with hK
  refine ⟨C₂, K, hC₂, (Real.exp_pos _).le, fun X ι _ _ _ _ G _ τ b z hz θ hθ w c hθr hwr hcr A B hA'
    hB' => ?_⟩
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hcr
  have hAc (x) : Continuous (A x) := by
    rw [funext (hA' x)]
    have (a : ι) := (hf (τ a)).continuous
    fun_prop
  have hAb (x t) : A x t ≤ Fintype.card ι * (M + M) - c / 2 := by
    rw [hA']
    exact sub_le_sub_right ((le_abs_self _).trans (abs_sum_sub_le_card_mul hM _ _ _)) _
  have hAB (x t) : A x t - B x t =
      ∑ a, (f (τ a) (Real.cos θ * b x a + Real.sin θ * (z x * t a)) - f (τ a) (b x a)) -
        (z x * (w * ((fun a => deriv (f (τ a)) (b x a)) ⬝ᵥ t)) + c / 2) := by
    rw [hA', hB']; ring
  have hKsq : K ^ 2 = Real.exp (C₁ * r + r + 4 * (r * D ^ 2)) := by
    rw [hK, ← Real.exp_nsmul]; congr 1; simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have h3 := memLp_two_prod_and_integral_sq_le (G := G)
      fun x => h₂ θ hθ ι τ (b x) (z x) w c (hz x)
    rw [integral_add (integrable_const _) .of_finite, integral_const, probReal_univ,
      one_smul] at h3
    simpa only [hAB] using h3
  · refine (memLp_two_prod_and_integral_sq_le (F := fun x t => Real.exp (A x t))
      (k := fun _ => K ^ 2) fun x => ⟨memLp_two_exp_of_continuous_of_le (hAc x) (hAb x),
        ?_⟩).imp_right fun h => h.trans_eq (by simp)
    have e (t : ι → ℝ) : Real.exp (A x t) ^ 2 = Real.exp (2 * ∑ a, (f (τ a) (Real.cos θ * b x a +
        Real.sin θ * (z x * t a)) - f (τ a) (b x a))) * Real.exp (-c) := by
      rw [hA', ← Real.exp_nsmul, ← Real.exp_add]; congr 1; simp; ring
    simp only [e]
    rw [integral_mul_const, hKsq]
    refine (mul_le_mul_of_nonneg_right (h₁ θ hθ ι τ (b x) _ (hz x)) (Real.exp_pos _).le).trans
      ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.2 ?_))
    linarith [neg_abs_le c, mul_le_mul_of_nonneg_left hθr hC₁, mul_nonneg hr0 (sq_nonneg D)]
  · refine (memLp_two_prod_and_integral_sq_le (F := fun x t => Real.exp (B x t))
      (k := fun _ => K ^ 2) fun x => ?_).imp_right fun h => h.trans_eq (by simp)
    have hBu (t : ι → ℝ) : B x t = ((z x * w) • fun a => deriv (f (τ a)) (b x a)) ⬝ᵥ t := by
      rw [hB', smul_dotProduct, smul_eq_mul, mul_assoc]
    simp only [hBu]
    refine (memLp_two_exp_dotProduct_and_integral_sq_eq _).imp_right fun h => h.trans_le
      ((Real.exp_le_exp.2 ?_).trans_eq hKsq.symm)
    have h1 := smul_dotProduct_smul_self_le (fun a => hD (τ a) (b x a)) (z x * w)
    rw [mul_pow, hz, one_mul] at h1
    linarith [mul_le_mul_of_nonneg_right hwr (sq_nonneg D), mul_nonneg hC₁ hr0,
      mul_nonneg hr0 (sq_nonneg D)]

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
  obtain ⟨M, hM⟩ := HasCompactSupport.exists_forall_norm_le hfc fun ϑ => (hf ϑ).continuous
  refine ⟨C + 2 * K, by positivity, fun S ι _ _ _ _ _ τ H b θ hθ w c hθr hwr hcr ε hε h => ?_⟩
  set G := Measure.count.tilted fun x : S × ℤˣ => H x.1 with hG
  have hGp : IsProbabilityMeasure G := isProbabilityMeasure_tilted .of_finite
  let v : S → ι → ℝ := fun σ a => deriv (f (τ a)) (b σ a)
  let A : S × ℤˣ → (ι → ℝ) → ℝ := fun x t =>
    ∑ a, (f (τ a) (Real.cos θ * b x.1 a + Real.sin θ * (((x.2 : ℤ) : ℝ) * t a)) - f (τ a) (b x.1 a))
  let B : S × ℤˣ → (ι → ℝ) → ℝ := fun x t => ((x.2 : ℤ) : ℝ) * (w * (v x.1 ⬝ᵥ t))
  have hz (z : ℤˣ) : ((z : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num
  have hAm (x) : Measurable (A x) := by
    have (a : ι) := (hf (τ a)).continuous.measurable
    fun_prop
  have hBm (x) : Measurable (B x) := by fun_prop
  obtain ⟨⟨hd, hdε⟩, ⟨hA, hAK⟩, hB, hBK⟩ := h₀ (S × ℤˣ) ι G τ (fun x => b x.1)
    (fun x => ((x.2 : ℤ) : ℝ)) (fun x => hz x.2) θ hθ w c hθr hwr hcr (fun x t => A x t - c / 2) B
      (fun x t => rfl) fun x t => rfl
  replace hdε := hdε.trans (le_trans (by
    rw [hG, integral_count_tilted_prod_units]
    simp only [add_self_div_two]
    gcongr
    linarith) h)
  have hcosh (t : ι → ℝ) : ∫ x, Real.exp (B x t) ∂G =
      ∫ σ, Real.cosh (w * (v σ ⬝ᵥ t)) ∂Measure.count.tilted H := by
    rw [hG, integral_count_tilted_prod_units]
    simp [B, Real.cosh_eq]
  have hP : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
  have hB1 (t : ι → ℝ) : 1 ≤ ∫ x, Real.exp (B x t) ∂G := by
    rw [hcosh]
    exact (by simp : (1 : ℝ) = ∫ _, (1 : ℝ) ∂Measure.count.tilted H).le.trans
      (integral_mono .of_finite .of_finite fun σ => Real.one_le_cosh _)
  constructor
  · have key := abs_const_add_integral_log_sub_le hK0 hε hAm
      (fun x t => abs_sum_sub_le_card_mul hM _ _ _) hd hA hB hdε hAK hBK hB1
    simp only [hcosh] at key
    exact key.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hε)
  · intro R _ F a hF
    have ha : 0 ≤ a := (abs_nonneg _).trans (hF fun _ => Classical.arbitrary _)
    refine (abs_integral_integral_pi_tilted_add_sub_le hK0 hε hAm hBm hd hA hB hdε hAK hBK hB1
      hF).trans ?_
    gcongr
    linarith

end ProbabilityTheory

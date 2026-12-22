/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RotationIncrement
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.MeanSquareEnergyComparison
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteReplicaTilted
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

* `ProbabilityTheory.exists_forall_ising_spin_rotation_le`: the lower bound for the mean free energy
  and the comparison of the replica averages.
* `MeasureTheory.integral_count_tilted_prod_units`: averages over a state and a uniform Ising spin.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace ProbabilityTheory

/-- If the state space is finite, a jointly measurable function whose sections are square integrable
is square integrable for the product measure. -/
theorem memLp_two_prod_of_forall {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] [Finite X]
    [MeasurableSingletonClass X] {G : Measure X} [IsProbabilityMeasure G] {γ : Measure T}
    [SFinite γ] {F : X → T → ℝ} (hF : ∀ x, Measurable (F x)) (h : ∀ x, MemLp (F x) 2 γ) :
    MemLp (fun p : X × T => F p.1 p.2) 2 (G.prod γ) ∧
      ∫ p : X × T, F p.1 p.2 ^ 2 ∂G.prod γ = ∫ x, ∫ t, F x t ^ 2 ∂γ ∂G := by
  have hm : Measurable fun p : X × T => F p.1 p.2 := measurable_from_prod_countable_right hF
  have hi : Integrable (fun p : X × T => F p.1 p.2 ^ 2) (G.prod γ) :=
    (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).2
      ⟨ae_of_all _ fun x => (h x).integrable_sq, .of_finite⟩
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi, integral_prod _ hi⟩

/-- **Averages over a state and an independent uniform Ising spin.** -/
theorem _root_.MeasureTheory.integral_count_tilted_prod_units {S : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (H : S → ℝ) (ψ : S × ℤˣ → ℝ) :
    ∫ x, ψ x ∂(Measure.count.tilted fun x : S × ℤˣ => H x.1) =
      ∫ σ, (ψ (σ, 1) + ψ (σ, -1)) / 2 ∂Measure.count.tilted H := by
  have := Fintype.ofFinite S
  have hpos : 0 < ∑ σ, Real.exp (H σ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have h1 := mul_integral_count_tilted (fun x : S × ℤˣ => H x.1) ψ
  have h2 := mul_integral_count_tilted H fun σ => (ψ (σ, 1) + ψ (σ, -1)) / 2
  simp only [Fintype.sum_prod_type, sum_units_int, ← two_mul, ← Finset.mul_sum] at h1
  refine mul_left_cancel₀ (mul_pos two_pos hpos).ne' ?_
  rw [h1, mul_assoc, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- **An added Ising spin that rotates the fields by a small angle** has, up to an error `C ε`, the
effect of the linear energy `z * w * ∑ a, f' (b σ a) * t a + c / 2`. The first part bounds the mean
free energy from below. The second part compares the mean averages of an observable `|F| ≤ A` of
finitely many replicas. The constant `C` depends only on `f` and on the bound `r` for
`card ι * θ ^ 2`, `card ι * w ^ 2` and `|c|`. -/
theorem exists_forall_ising_spin_rotation_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) (r : ℝ) : ∃ C, 0 ≤ C ∧
      ∀ (S ι : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
        [Fintype ι] (H : S → ℝ) (b : S → ι → ℝ), ∀ θ ∈ Icc (0 : ℝ) 1, ∀ w c : ℝ,
      Fintype.card ι * θ ^ 2 ≤ r → Fintype.card ι * w ^ 2 ≤ r → |c| ≤ r → ∀ ε, 0 ≤ ε →
      C * (Fintype.card ι * θ ^ 4 + Fintype.card ι ^ 2 * θ ^ 6 + Fintype.card ι * (θ - w) ^ 2) +
        ∫ σ, (θ ^ 2 * ∑ a, (deriv (deriv f) (b σ a) - b σ a * deriv f (b σ a)) - c) ^ 2
          ∂(Measure.count.tilted H) ≤ ε ^ 2 →
      c / 2 + ∫ t, Real.log (∫ σ, Real.cosh (w * ((fun a => deriv f (b σ a)) ⬝ᵥ t))
            ∂(Measure.count.tilted H)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) -
          ∫ t, Real.log (∫ x : S × ℤˣ, Real.exp (∑ a, (f (Real.cos θ * b x.1 a +
            Real.sin θ * (((x.2 : ℤ) : ℝ) * t a)) - f (b x.1 a)))
              ∂(Measure.count.tilted fun x : S × ℤˣ => H x.1))
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ C * ε ∧
      ∀ (R : Type*) [Fintype R] (F : (R → S × ℤˣ) → ℝ) (A : ℝ), (∀ σ, |F σ| ≤ A) →
        |∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x : S × ℤˣ => H x.1 +
            ∑ a, (f (Real.cos θ * b x.1 a + Real.sin θ * (((x.2 : ℤ) : ℝ) * t a)) - f (b x.1 a)))
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1) -
          ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x : S × ℤˣ => H x.1 +
            ((x.2 : ℤ) : ℝ) * (w * ((fun a => deriv f (b x.1 a)) ⬝ᵥ t)))
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤ A * (Fintype.card R * (4 * (C * ε))) := by
  have hf1 : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_integral_exp_sum_rotation_sub_le hf hfc 2
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_integral_sq_sum_rotation_sub_le hf hfc
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨D, hD⟩ := hfc.deriv.exists_bound_of_continuous hf1
  simp only [Real.norm_eq_abs] at hM hD
  set K := Real.exp ((C₁ * r + r + 4 * (r * D ^ 2)) / 2) with hK
  refine ⟨C₂ + K, by positivity, fun S ι _ _ _ _ _ H b θ hθ w c hθr hwr hcr ε hε h => ?_⟩
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hcr
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1 with hγ
  set G := Measure.count.tilted fun x : S × ℤˣ => H x.1 with hG
  have hGp : IsProbabilityMeasure G := isProbabilityMeasure_tilted .of_finite
  let v : S → ι → ℝ := fun σ a => deriv f (b σ a)
  let A₀ : S × ℤˣ → (ι → ℝ) → ℝ := fun x t =>
    ∑ a, (f (Real.cos θ * b x.1 a + Real.sin θ * (((x.2 : ℤ) : ℝ) * t a)) - f (b x.1 a))
  let A : S × ℤˣ → (ι → ℝ) → ℝ := fun x t => A₀ x t - c / 2
  let B : S × ℤˣ → (ι → ℝ) → ℝ := fun x t => ((x.2 : ℤ) : ℝ) * (w * (v x.1 ⬝ᵥ t))
  have hz (z : ℤˣ) : ((z : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num
  have hA₀c (x) : Continuous (A₀ x) := by
    refine continuous_finsetSum _ fun a _ => ?_
    have := hf.continuous
    fun_prop
  have hA₀b (x t) : |A₀ x t| ≤ Fintype.card ι * (M + M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (M + M)
      fun a _ => (abs_sub _ _).trans (add_le_add (hM _) (hM _))).trans_eq (by simp; ring))
  have hBc (x) : Continuous (B x) := by fun_prop
  -- the three second moments
  have hd := memLp_two_prod_of_forall (G := G) (γ := γ) (F := fun x t => A x t - B x t)
    (fun x => ((hA₀c x).sub continuous_const |>.sub (hBc x)).measurable) (fun x => by
      refine (h₂ θ hθ ι (b x.1) ((x.2 : ℤ) : ℝ) w c (hz x.2)).1.ae_eq (ae_of_all _ fun t => ?_)
      simp only [A, A₀, B, v]; ring)
  have hA := memLp_two_prod_of_forall (G := G) (γ := γ) (F := fun x t => Real.exp (A x t))
    (fun x => (((hA₀c x).sub continuous_const).measurable).exp) (fun x =>
      .of_bound (((hA₀c x).sub continuous_const).measurable.exp).aestronglyMeasurable
        (Real.exp (Fintype.card ι * (M + M) + |c / 2|)) (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, Real.abs_exp]
          exact Real.exp_le_exp.2 ((le_abs_self _).trans ((abs_sub _ _).trans
            (add_le_add_left (hA₀b x t) _)))))
  have hBe (x) := integrable_and_integral_exp_sum_mul_sq_add_mul_pi_gaussianReal_le (ι := ι)
    (t := fun _ => 0) (fun _ => le_rfl) (fun _ => by norm_num)
    (fun a => 2 * (((x : S × ℤˣ).2 : ℤ) : ℝ) * w * v x.1 a)
  have hBsq (x : S × ℤˣ) (t : ι → ℝ) : Real.exp (B x t) ^ 2 =
      Real.exp (∑ a, (0 * t a ^ 2 + 2 * ((x.2 : ℤ) : ℝ) * w * v x.1 a * t a)) := by
    rw [← Real.exp_nsmul]
    congr 1
    simp only [B, dotProduct, Finset.mul_sum, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => by push_cast; ring
  have hB := memLp_two_prod_of_forall (G := G) (γ := γ) (F := fun x t => Real.exp (B x t))
    (fun x => (hBc x).measurable.exp) (fun x => by
      refine (memLp_two_iff_integrable_sq (hBc x).measurable.exp.aestronglyMeasurable).2 ?_
      simp only [hBsq]
      exact (hBe x).1)
  have hKsq : K ^ 2 = Real.exp (C₁ * r + r + 4 * (r * D ^ 2)) := by
    rw [hK, ← Real.exp_nsmul]; congr 1; simp; ring
  have hAK : ∫ p : (S × ℤˣ) × (ι → ℝ), Real.exp (A p.1 p.2) ^ 2 ∂G.prod γ ≤ K ^ 2 := by
    rw [hA.2, hKsq]
    refine (integral_mono .of_finite (integrable_const (Real.exp (C₁ * r + r + 4 * (r * D ^ 2))))
      fun x => ?_).trans_eq (by simp)
    have e (t : ι → ℝ) : Real.exp (A x t) ^ 2 = Real.exp (2 * A₀ x t) * Real.exp (-c) := by
      rw [← Real.exp_nsmul, ← Real.exp_add]; congr 1; simp [A]; ring
    simp only [e]
    rw [integral_mul_const]
    calc _ ≤ Real.exp (C₁ * Fintype.card ι * θ ^ 2) * Real.exp (-c) :=
          mul_le_mul_of_nonneg_right (h₁ θ hθ ι (b x.1) _ (hz x.2)) (Real.exp_pos _).le
      _ ≤ _ := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hθr hC₁
          have : 0 ≤ r * D ^ 2 := by positivity
          linarith [neg_abs_le c]
  have hBK : ∫ p : (S × ℤˣ) × (ι → ℝ), Real.exp (B p.1 p.2) ^ 2 ∂G.prod γ ≤ K ^ 2 := by
    rw [hB.2, hKsq]
    refine (integral_mono .of_finite (integrable_const (Real.exp (C₁ * r + r + 4 * (r * D ^ 2))))
      fun x => ?_).trans_eq (by simp)
    simp only [hBsq]
    refine (hBe x).2.trans (Real.exp_le_exp.2 ?_)
    have h1 : ∑ a, (2 * 0 + (2 * ((x.2 : ℤ) : ℝ) * w * v x.1 a) ^ 2) ≤
        Fintype.card ι * (4 * w ^ 2 * D ^ 2) := by
      refine (Finset.sum_le_card_nsmul _ _ (4 * w ^ 2 * D ^ 2) fun a _ => ?_).trans_eq (by simp)
      have := sq_le_sq' (abs_le.1 (hD (b x.1 a))).1 (abs_le.1 (hD (b x.1 a))).2
      calc _ = 4 * w ^ 2 * deriv f (b x.1 a) ^ 2 * ((x.2 : ℤ) : ℝ) ^ 2 := by simp only [v]; ring
        _ ≤ _ := by rw [hz, mul_one]; gcongr
    have h2 := mul_le_mul_of_nonneg_right hwr (sq_nonneg D)
    have h3 := mul_nonneg hC₁ hr0
    linarith
  have hfst (g : S → ℝ) : ∫ x : S × ℤˣ, g x.1 ∂G = ∫ σ, g σ ∂Measure.count.tilted H := by
    simp only [hG, integral_count_tilted_prod_units, add_self_div_two]
  have hdε : ∫ p : (S × ℤˣ) × (ι → ℝ), (A p.1 p.2 - B p.1 p.2) ^ 2 ∂G.prod γ ≤ ε ^ 2 := by
    rw [hd.2]
    set Q := Fintype.card ι * θ ^ 4 + Fintype.card ι ^ 2 * θ ^ 6 + Fintype.card ι * (θ - w) ^ 2
    have hQ : 0 ≤ Q := by positivity
    refine (integral_mono .of_finite .of_finite fun x => ?_).trans ((hfst fun σ => C₂ * Q +
      (θ ^ 2 * ∑ a, (deriv (deriv f) (b σ a) - b σ a * deriv f (b σ a)) - c) ^ 2).le.trans ?_)
    · refine le_trans (le_of_eq ?_) (h₂ θ hθ ι (b x.1) ((x.2 : ℤ) : ℝ) w c (hz x.2)).2
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [A, A₀, B, v]; ring
    · have : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
      rw [integral_add .of_finite .of_finite, integral_const, probReal_univ, one_smul]
      refine le_trans ?_ h
      gcongr
      linarith [Real.exp_pos ((C₁ * r + r + 4 * (r * D ^ 2)) / 2)]
  have hcosh (t : ι → ℝ) : ∫ x, Real.exp (B x t) ∂G =
      ∫ σ, Real.cosh (w * (v σ ⬝ᵥ t)) ∂Measure.count.tilted H := by
    rw [hG, integral_count_tilted_prod_units]
    simp [B, Real.cosh_eq]
  have hKC : K ≤ C₂ + K := by linarith
  have hKε : 1⁻¹ * (K * ε) ≤ (C₂ + K) * ε := by
    rw [inv_one, one_mul]
    exact mul_le_mul_of_nonneg_right hKC hε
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
  have hiA₀ : Integrable (fun t => Real.log (∫ x, Real.exp (A₀ x t) ∂G)) γ := by
    refine .of_bound (Measurable.aestronglyMeasurable ?_) (Fintype.card ι * (M + M))
      (ae_of_all _ fun t => ?_)
    · exact ((measurable_from_prod_countable_right (f := Function.uncurry fun x t =>
        Real.exp (A₀ x t)) fun x => (hA₀c x).measurable.exp).stronglyMeasurable.integral_prod_left
          ).measurable.log
    · have hZ : 0 < ∫ x, Real.exp (A₀ x t) ∂G := integral_exp_pos .of_finite
      rw [Real.norm_eq_abs, abs_le, Real.le_log_iff_exp_le hZ, Real.log_le_iff_le_exp hZ]
      constructor
      · exact (by simp : _ = ∫ _, Real.exp (-(Fintype.card ι * (M + M))) ∂G).le.trans
          (integral_mono .of_finite .of_finite fun x => Real.exp_le_exp.2 (abs_le.1 (hA₀b x t)).1)
      · exact (integral_mono .of_finite .of_finite fun x =>
          Real.exp_le_exp.2 (abs_le.1 (hA₀b x t)).2).trans_eq
            (by simp : ∫ _, Real.exp (Fintype.card ι * (M + M)) ∂G = _)
  constructor
  · have key := integral_log_integral_exp_sub_le_of_integral_sq_le (Real.exp_pos _).le hε one_pos
      hd.1 hA.1 hB.1 hdε hBK (ae_of_all _ hB1) ?_ ?_
    · refine le_trans (le_of_eq ?_) (key.trans hKε)
      simp only [hZA, hcosh]
      rw [integral_sub hiA₀ (integrable_const _), integral_const, probReal_univ, one_smul]
      ring
    · simp only [hZA]
      exact hiA₀.sub (integrable_const _)
    · have h1 := (hB.1.integrable (by norm_num)).integral_prod_right
      refine h1.mono' (h1.aestronglyMeasurable.aemeasurable.log).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (hB1 t))]
      exact (Real.log_le_sub_one_of_pos (one_pos.trans_le (hB1 t))).trans (sub_le_self _ zero_le_one)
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
      (Real.exp_pos _).le hε one_pos hd.1 hA.1 hB.1 hdε hAK hBK (ae_of_all _ hB1)
      (Measurable.of_discrete.aestronglyMeasurable) hF ?_ ?_
    · have ha : 0 ≤ a := (abs_nonneg _).trans (hF fun _ => Classical.arbitrary _)
      simp only [e1, e2] at key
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

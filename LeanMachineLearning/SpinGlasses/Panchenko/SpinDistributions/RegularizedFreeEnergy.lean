/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.FinCutoff
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.CavityOverlapFunctional

/-!
# Concentration of the free energy with the regularizing perturbation

The regularizing perturbation of a Gaussian energy on a finite set consists of two Poisson numbers
of terms `log cosh z k` and `y k`. The free energy of the perturbed energy is concentrated around
its mean. For fixed numbers of terms it is the free energy of a Gaussian field on the configurations
with additional signs, so its deviation is bounded by the standard deviation of the field. The mean
free energy is Lipschitz in the numbers of terms, by the comparison of covariances, and the
deviation of a Poisson variable with the mean `c` is at most `√c`.

The same comparison shows that the perturbation changes the mean free energy by at most
`c (a₀ + b₀)`, where `a₀` and `b₀` bound the covariances. So it does not change the limit of the
free energy, if `c` is small compared with the size of the system.

The concentration is needed for the Ghirlanda–Guerra identities of the perturbed system. The book
does not discuss this point.

## Main results

* `SpinGlasses.sum_exp_add_signs_eq`: the partition function in terms of signs.
* `SpinGlasses.integral_abs_log_sum_exp_add_regularizing_sub_le`: the deviation for fixed numbers of
  terms.
* `SpinGlasses.abs_integral_log_sum_exp_add_regularizing_sub_le`: the mean free energy is Lipschitz
  in the numbers of terms.
* `SpinGlasses.integral_abs_log_sum_exp_perturbedDisorder_sub_le`: the deviation of the free energy.
* `SpinGlasses.abs_integral_log_sum_exp_perturbedDisorder_sub_le`,
  `SpinGlasses.tendsto_integral_log_sum_exp_perturbedDisorder_div_iff`: the perturbation does not
  change the limit of the free energy.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.2 and 4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal

namespace SpinGlasses

open scoped CavityPerturbation

/-- **The partition function in terms of signs.** The partition function of the energy `E` with the
perturbation `∑ k < i, log cosh z k + ∑ k < j, y k` is, up to a factor, the one of the energy
`E + ∑ k < i, δ k z k + ∑ k < j, y k` on the product with the signs `δ`. The number `I` of the signs
can be larger than `i`, so different `i` are compared on the same set. -/
theorem sum_exp_add_signs_eq {α : Type*} [Fintype α] (E : α → ℝ) {i j I J : ℕ} (hI : i ≤ I)
    (hJ : j ≤ J)
    (w : (ℕ → EuclideanSpace ℝ α) × (ℕ → EuclideanSpace ℝ α)) :
    ∑ x : α × (Fin I → ℤˣ), exp (E x.1 + (∑ k : Fin I, (if (k : ℕ) < i then 1 else 0) *
      ((x.2 k : ℤ) : ℝ) * w.1 k x.1 + ∑ k : Fin J, (if (k : ℕ) < j then 1 else 0) * w.2 k x.1)) =
      2 ^ I * ∑ a, exp (E a + regularizing(i, j, w; a)) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∑ k : Fin J, (if (k : ℕ) < j then 1 else 0) * w.2 k a = ∑ k : Fin j, w.2 k a := by
    simpa only [ite_mul, one_mul, zero_mul] using Fin.sum_univ_ite_val_lt hJ fun k => w.2 k a
  have h2 : ∑ k : Fin I, log (cosh ((if (k : ℕ) < i then 1 else 0) * w.1 k a)) =
      ∑ k : Fin i, log (cosh (w.1 k a)) := by
    refine (Finset.sum_congr rfl fun k _ => ?_).trans
      (Fin.sum_univ_ite_val_lt hI fun k => log (cosh (w.1 k a)))
    split_ifs <;> simp
  have h3 := Real.sum_exp_sum_units_mul_eq_exp_sum_log_cosh fun k : Fin I =>
    (if (k : ℕ) < i then 1 else 0) * w.1 k a
  rw [h2, Fintype.card_fin] at h3
  calc _ = ∑ δ : Fin I → ℤˣ, exp (E a + ∑ k : Fin j, w.2 k a) *
        exp (∑ k, ((δ k : ℤ) : ℝ) * ((if (k : ℕ) < i then 1 else 0) * w.1 k a)) :=
      Finset.sum_congr rfl fun δ _ => by
        rw [← exp_add, h1, add_assoc, add_comm (∑ k : Fin j, _)]
        simp only [mul_left_comm, mul_assoc]
    _ = _ := by
      rw [← Finset.mul_sum, h3, mul_left_comm, ← exp_add, add_assoc, add_comm (∑ k : Fin j, _)]
variable {α Ω₀ : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [MeasurableSpace Ω₀] {P : Measure Ω₀} {H : Ω₀ → α → ℝ}
  {A B : Matrix α α ℝ} (hH : HasGaussianLaw H P) (hH0 : ∀ a, ∫ ω, H ω a ∂P = 0)
  (hA : A.PosSemidef) (hB : B.PosSemidef) {V a₀ b₀ : ℝ} (hV : ∀ a, ∫ ω, H ω a ^ 2 ∂P ≤ V)
  (hAa : ∀ a a', |A a a'| ≤ a₀) (hBb : ∀ a a', |B a a'| ≤ b₀)

/-- The free energy of the energy `H` with the regularizing perturbation. -/
local notation "freeEnergy(" i ", " j ", " ω ")" =>
  log (∑ a, exp (H (Prod.fst ω) a + regularizing(i, j, Prod.snd ω; a)))

omit [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω₀] in
/-- The free energy in terms of signs. -/
private theorem freeEnergy_eq {i j I J : ℕ} (hI : i ≤ I) (hJ : j ≤ J)
    (ω : Ω₀ × (ℕ → EuclideanSpace ℝ α) × (ℕ → EuclideanSpace ℝ α)) :
    freeEnergy(i, j, ω) = log (∑ x : α × (Fin I → ℤˣ), exp ((H ω.1 x.1 +
      (∑ k : Fin I, (if (k : ℕ) < i then 1 else 0) * ((x.2 k : ℤ) : ℝ) * ω.2.1 k x.1 +
        ∑ k : Fin J, (if (k : ℕ) < j then 1 else 0) * ω.2.2 k x.1)) + 0)) - I * log 2 := by
  simp only [add_zero]
  rw [sum_exp_add_signs_eq (H ω.1) hI hJ ω.2, log_mul (by positivity)
    (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne', log_pow]
  ring

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
include hH hH0 hA hB hV hAa hBb in
/-- **The deviation of the free energy for fixed numbers of terms** is at most
`√(V + i a₀ + j b₀)`. -/
theorem integral_abs_log_sum_exp_add_regularizing_sub_le (i j : ℕ) :
    Integrable (fun ω => freeEnergy(i, j, ω)) (P.prod copies(A, B)) ∧
    ∫ ω, |freeEnergy(i, j, ω) - ∫ ω', freeEnergy(i, j, ω') ∂(P.prod copies(A, B))|
      ∂(P.prod copies(A, B)) ≤ √(V + (i * a₀ + j * b₀)) := by
  have := hH.isProbabilityMeasure
  obtain ⟨h1, h2, h3⟩ := hasGaussianLaw_add_sum_units_mul_add hH hH0 hA hB
    (fun k : Fin i => if (k : ℕ) < i then 1 else 0) (fun k : Fin j => if (k : ℕ) < j then 1 else 0)
    fun ω x => rfl
  have hi := (h1.memLp_log_sum_exp fun _ => 0).integrable one_le_two
  have h := integral_abs_log_sum_exp_sub_le_sqrt_of_hasGaussianLaw (g := fun x ω => _) h1
    (v := V + (i * a₀ + j * b₀)) (fun x => ?_) fun _ => 0
  · simp only [freeEnergy_eq (H := H) le_rfl le_rfl]
    refine ⟨hi.sub (integrable_const _), ?_⟩
    rw [integral_sub hi (integrable_const _)]
    simpa using h
  · simp only [sq] at h3 ⊢
    rw [h3 x x]
    have h4 := hV x.1
    have h5 := (le_abs_self _).trans (hAa x.1 x.1)
    have h6 := (le_abs_self _).trans (hBb x.1 x.1)
    simp only [sq] at h4
    simp [Int.cast_units_mul_self]
    nlinarith [mul_le_mul_of_nonneg_left h5 i.cast_nonneg,
      mul_le_mul_of_nonneg_left h6 j.cast_nonneg]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
include hH hH0 hA hB hAa hBb in
/-- **The mean free energy is Lipschitz in the numbers of terms** of the perturbation. -/
theorem abs_integral_log_sum_exp_add_regularizing_sub_le (p q : ℕ × ℕ) :
    |∫ ω, freeEnergy(p.1, p.2, ω) ∂(P.prod copies(A, B)) -
      ∫ ω, freeEnergy(q.1, q.2, ω) ∂(P.prod copies(A, B))| ≤
      a₀ * |(p.1 : ℝ) - q.1| + b₀ * |(p.2 : ℝ) - q.2| := by
  obtain ⟨hp, hp0, hpc⟩ := hasGaussianLaw_add_sum_units_mul_add hH hH0 hA hB
    (fun k : Fin (max p.1 q.1) => if (k : ℕ) < p.1 then 1 else 0)
    (fun k : Fin (max p.2 q.2) => if (k : ℕ) < p.2 then 1 else 0) fun ω x => rfl
  obtain ⟨hq, hq0, hqc⟩ := hasGaussianLaw_add_sum_units_mul_add hH hH0 hA hB
    (fun k : Fin (max p.1 q.1) => if (k : ℕ) < q.1 then 1 else 0)
    (fun k : Fin (max p.2 q.2) => if (k : ℕ) < q.2 then 1 else 0) fun ω x => rfl
  have h := abs_integral_log_sum_exp_sub_le_of_covariance
    (δ := a₀ * |(p.1 : ℝ) - q.1| + b₀ * |(p.2 : ℝ) - q.2|)
    (X := fun x ω => _) (Y := fun x ω => _) hq hp hq0 hp0 (fun x x' => ?_) fun _ => 0
  · have := hH.isProbabilityMeasure
    have hip := (hp.memLp_log_sum_exp fun _ => 0).integrable one_le_two
    have hiq := (hq.memLp_log_sum_exp fun _ => 0).integrable one_le_two
    simp only [freeEnergy_eq (H := H) (le_max_left p.1 q.1) (le_max_left p.2 q.2),
      freeEnergy_eq (H := H) (le_max_right p.1 q.1) (le_max_right p.2 q.2)]
    rw [integral_sub hip (integrable_const _), integral_sub hiq (integrable_const _),
      sub_sub_sub_cancel_right]
    exact h
  · rw [hpc, hqc]
    have e1 : |∑ k : Fin (max p.1 q.1), ((if (k : ℕ) < p.1 then (1 : ℝ) else 0) ^ 2 -
        (if (k : ℕ) < q.1 then 1 else 0) ^ 2) * (((x.2 k : ℤ) : ℝ) * ((x'.2 k : ℤ) : ℝ))| ≤
        |(p.1 : ℝ) - q.1| := by
      rw [← Fin.sum_univ_abs_ite_sq_sub_ite_sq (le_max_left p.1 q.1) (le_max_right p.1 q.1)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one, mul_one]
    have e2 : |∑ k : Fin (max p.2 q.2), ((if (k : ℕ) < p.2 then (1 : ℝ) else 0) ^ 2 -
        (if (k : ℕ) < q.2 then 1 else 0) ^ 2)| ≤ |(p.2 : ℝ) - q.2| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Fin.sum_univ_abs_ite_sq_sub_ite_sq (le_max_left _ _) (le_max_right _ _))
    simp only [sub_mul, Finset.sum_sub_distrib] at e1 e2
    rw [show ∀ s a b c d e f : ℝ, s + a * b + c * d - (s + e * b + f * d) =
      b * (a - e) + d * (c - f) by intros; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul (hAa _ _) e1 (abs_nonneg _) ((abs_nonneg _).trans (hAa x.1 x'.1))
    · exact mul_le_mul (hBb _ _) e2 (abs_nonneg _) ((abs_nonneg _).trans (hBb x.1 x'.1))

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
include hH hH0 hA hB hV hAa hBb in
/-- **The free energy of the energy with the regularizing perturbation is concentrated.** Its mean
absolute deviation is at most `√(V + c (a₀ + b₀)) + 2 (a₀ + b₀) √c`, if the two Poisson numbers of
terms have the mean `c`, the energy has second moments at most `V`, and the covariances of the terms
are at most `a₀` and `b₀`. -/
theorem integral_abs_log_sum_exp_perturbedDisorder_sub_le
    (c : ℝ≥0) {φ : (ℕ × ℕ) × Ω₀ × (ℕ → EuclideanSpace ℝ α) × (ℕ → EuclideanSpace ℝ α) → ℝ}
    (hφ : ∀ ω, φ ω = freeEnergy(ω.1.1, ω.1.2, ω.2)) :
    Integrable φ perturbedDisorder[P, A, B; c] ∧
    ∫ ω, |φ ω - ∫ ω', φ ω' ∂perturbedDisorder[P, A, B; c]| ∂perturbedDisorder[P, A, B; c] ≤
      √(V + c * (a₀ + b₀)) + 2 * (a₀ + b₀) * √c := by
  have := hH.isProbabilityMeasure
  let a : α := Classical.arbitrary α
  have ha : 0 ≤ a₀ := (abs_nonneg _).trans (hAa a a)
  have hb : 0 ≤ b₀ := (abs_nonneg _).trans (hBb a a)
  have hV0 : 0 ≤ V := (integral_nonneg fun ω => sq_nonneg _).trans (hV a)
  set ρ := (poissonMeasure c).prod (poissonMeasure c) with hρ
  set Q := P.prod copies(A, B) with hQ
  let m : ℕ × ℕ → ℝ := fun p => ∫ ω, φ (p, ω) ∂Q
  let s : ℕ × ℕ → ℝ := fun p => V + (p.1 * a₀ + p.2 * b₀)
  have h1 := fun p : ℕ × ℕ => integral_abs_log_sum_exp_add_regularizing_sub_le hH hH0 hA hB hV hAa
    hBb p.1 p.2
  have h2 := integral_norm_sub_integral_prod_poissonMeasure_le (g := m) ha hb (fun p q => by
    simp only [m, hφ]
    exact abs_integral_log_sum_exp_add_regularizing_sub_le hH hH0 hA hB hAa hBb p q) c c
  have hn := integrable_natCast_poissonMeasure c
  have i1 : Integrable (fun p : ℕ × ℕ => (p.1 : ℝ) * a₀) ρ := (hn.comp_fst _).mul_const a₀
  have i2 : Integrable (fun p : ℕ × ℕ => (p.2 : ℝ) * b₀) ρ := (hn.comp_snd _).mul_const b₀
  have hs : Integrable s ρ := (integrable_const V).add (i1.add i2)
  have hs0 : ∀ p, 0 ≤ s p := fun p => by positivity
  have hsm : ∫ p, s p ∂ρ = V + c * (a₀ + b₀) := by
    refine (integral_add (integrable_const V) (i1.add i2)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add i1 i2, integral_mul_const, integral_mul_const,
      integral_fun_fst (f := fun n : ℕ => (n : ℝ)), integral_fun_snd (f := fun n : ℕ => (n : ℝ)),
      TauCeti.Probability.integral_natCast_poissonMeasure]
    simp
    ring
  have hsq : Integrable (fun p => √(s p)) ρ :=
    (hs.add (integrable_const 1)).mono' .of_discrete (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sqrt_nonneg _)]
      exact sqrt_le_iff.2 ⟨by simp only [Pi.add_apply]; linarith [hs0 p], by
        simp only [Pi.add_apply]; nlinarith [hs0 p]⟩)
  have hm : AEStronglyMeasurable φ (ρ.prod Q) := by
    rw [funext hφ]
    have h : Measurable fun e : α → ℝ => log (∑ a, exp (e a)) := by fun_prop
    exact (h.comp_aemeasurable
      (aemeasurable_add_regularizing hH.aemeasurable A B c)).aestronglyMeasurable
  have hd : ∀ p, ∫ ω, |φ (p, ω) - m p| ∂Q ≤ √(s p) := fun p => by
    simpa only [m, hφ] using (h1 p).2
  have hi : Integrable φ (ρ.prod Q) := by
    refine (integrable_prod_iff hm).2
      ⟨ae_of_all _ fun p => by simpa only [hφ] using (h1 p).1, ?_⟩
    refine (hsq.add h2.1.abs).mono'
      hm.norm.integral_prod_right' (ae_of_all _ fun p => ?_)
    have hp : Integrable (fun ω => φ (p, ω)) Q := by simpa only [hφ] using (h1 p).1
    have hp' : Integrable (fun ω => |φ (p, ω) - m p|) Q := (hp.sub (integrable_const _)).abs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ ω, ‖φ (p, ω)‖ ∂Q ≤ ∫ ω, (|φ (p, ω) - m p| + |m p|) ∂Q :=
          integral_mono hp.norm (hp'.add (integrable_const _))
            fun ω => by simpa using abs_add_le (φ (p, ω) - m p) (m p)
      _ = ∫ ω, |φ (p, ω) - m p| ∂Q + |m p| := by
          rw [integral_add hp' (integrable_const _)]
          simp
      _ ≤ √(s p) + |m p| := by gcongr; exact hd p
  refine ⟨hi, (integral_norm_sub_integral_prod_le hi _).trans (add_le_add ?_ ?_)⟩
  · rw [← hsm]
    exact (integral_mono_of_nonneg (ae_of_all _ fun p => integral_nonneg fun _ => abs_nonneg _) hsq
      (ae_of_all _ hd)).trans (integral_sqrt_le_sqrt_integral_of_integrable hs (ae_of_all _ hs0))
  · rw [integral_prod _ hi]
    exact h2.2.trans_eq (by ring)

/-- **The regularizing perturbation changes the mean free energy by at most `c (a₀ + b₀)`,** if the
two Poisson numbers of terms have the mean `c` and the covariances of the terms are at most `a₀` and
`b₀` (Panchenko, the remark after Eq. (4.11)). -/
theorem abs_integral_log_sum_exp_perturbedDisorder_sub_le {α Ω₀ : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [MeasurableSpace Ω₀] {P : Measure Ω₀} {H : Ω₀ → α → ℝ}
    {A B : Matrix α α ℝ} (hH : HasGaussianLaw H P) (hH0 : ∀ a, ∫ ω, H ω a ∂P = 0)
    (hA : A.PosSemidef) (hB : B.PosSemidef) {a₀ b₀ : ℝ} (hAa : ∀ a a', |A a a'| ≤ a₀)
    (hBb : ∀ a a', |B a a'| ≤ b₀) (c : ℝ≥0) :
    |∫ ω, log (∑ a, exp (H ω.2.1 a + regularizing(ω.1.1, ω.1.2, ω.2.2; a)))
        ∂perturbedDisorder[P, A, B; c] - ∫ ω, log (∑ a, exp (H ω a)) ∂P| ≤ c * (a₀ + b₀) := by
  have := hH.isProbabilityMeasure
  obtain ⟨V, hV⟩ := Finite.exists_le fun a => ∫ ω, H ω a ^ 2 ∂P
  have hi := (integral_abs_log_sum_exp_perturbedDisorder_sub_le hH hH0 hA hB hV hAa hBb c
    fun _ => rfl).1
  let m : ℕ × ℕ → ℝ := fun p => ∫ ω, log (∑ a, exp (H ω.1 a + regularizing(p.1, p.2, ω.2; a)))
    ∂(P.prod copies(A, B))
  have h0 : m (0, 0) = ∫ ω, log (∑ a, exp (H ω a)) ∂P := by
    simpa [m] using integral_fun_fst (μ := P) (ν := copies(A, B))
      fun ω => log (∑ a, exp (H ω a))
  have hn := integrable_natCast_poissonMeasure c
  have i1 : Integrable (fun p : ℕ × ℕ => a₀ * (p.1 : ℝ) + b₀ * p.2)
      ((poissonMeasure c).prod (poissonMeasure c)) :=
    ((hn.comp_fst _).const_mul a₀).add ((hn.comp_snd _).const_mul b₀)
  have h1 : ∫ p : ℕ × ℕ, (a₀ * (p.1 : ℝ) + b₀ * p.2)
      ∂((poissonMeasure c).prod (poissonMeasure c)) = c * (a₀ + b₀) := by
    rw [integral_add ((hn.comp_fst _).const_mul a₀) ((hn.comp_snd _).const_mul b₀),
      integral_const_mul, integral_const_mul,
      integral_fun_fst (f := fun n : ℕ => (n : ℝ)), integral_fun_snd (f := fun n : ℕ => (n : ℝ)),
      TauCeti.Probability.integral_natCast_poissonMeasure]
    simp
    ring
  have hm : Integrable m ((poissonMeasure c).prod (poissonMeasure c)) := hi.integral_prod_left
  have h2 : ∫ p, (m p - m (0, 0)) ∂((poissonMeasure c).prod (poissonMeasure c)) =
      ∫ p, m p ∂((poissonMeasure c).prod (poissonMeasure c)) - m (0, 0) := by
    rw [integral_sub hm (integrable_const _)]
    simp
  have h3 := norm_integral_le_of_norm_le (f := fun p => m p - m (0, 0)) i1
    (ae_of_all _ fun p => (norm_eq_abs _).trans_le <| by
      simpa only [Nat.cast_zero, sub_zero, Nat.abs_cast] using
      abs_integral_log_sum_exp_add_regularizing_sub_le hH hH0 hA hB hAa hBb p (0, 0))
  rw [integral_prod _ hi, ← h0, ← h1]
  rwa [h2] at h3

/-- **The regularizing perturbation does not change the limit of the free energy** (Panchenko, the
remark after Eq. (4.11)). The covariances of the terms are bounded, and the mean number `c i` of
the terms is small compared with the size `n i` of the system. For `n N = N` this follows from
`c (N + 1) - c N → 0`, see `Filter.Tendsto.div_natCast_of_tendsto_sub`. -/
theorem tendsto_integral_log_sum_exp_perturbedDisorder_div_iff {ι : Type*} {l : Filter ι}
    {α Ω : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {H : ∀ i, Ω i → α i → ℝ}
    {A B : ∀ i, Matrix (α i) (α i) ℝ} (hH : ∀ i, HasGaussianLaw (H i) (P i))
    (hH0 : ∀ i a, ∫ ω, H i ω a ∂P i = 0) (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    {a₀ b₀ : ℝ} (hAa : ∀ i a a', |A i a a'| ≤ a₀) (hBb : ∀ i a a', |B i a a'| ≤ b₀)
    {c : ι → ℝ≥0} {n : ι → ℝ}
    (hc : Tendsto (fun i => (c i : ℝ) / n i) l (𝓝 0)) {p : ℝ} :
    Tendsto (fun i => (∫ ω, log (∑ a, exp (H i ω.2.1 a + regularizing(ω.1.1, ω.1.2, ω.2.2; a)))
        ∂perturbedDisorder[P i, A i, B i; c i]) / n i) l (𝓝 p) ↔
      Tendsto (fun i => (∫ ω, log (∑ a, exp (H i ω a)) ∂P i) / n i) l (𝓝 p) := by
  refine tendsto_iff_of_dist (squeeze_zero_norm (a := fun i => |(c i : ℝ) / n i| * (a₀ + b₀))
    (fun i => ?_) (by simpa using hc.abs.mul_const (a₀ + b₀)))
  rw [norm_of_nonneg dist_nonneg, dist_eq, ← sub_div, abs_div, abs_div, NNReal.abs_eq,
    div_mul_eq_mul_div]
  gcongr
  exact abs_integral_log_sum_exp_perturbedDisorder_sub_le (hH i) (hH0 i) (hA i) (hB i) (hAa i)
    (hBb i) (c i)

end SpinGlasses

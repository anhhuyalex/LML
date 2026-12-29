/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance

/-!
# Splitting Gaussian variance in a marked Gibbs replica average

Separate a fixed part of the thermal variance and integrate it out with the marks. Two
common Gaussian coordinates keep the remaining path in the square-root form used by the
confined Gibbs derivative theorem. This is the change of variables used for Talagrand
Theorem 3.2.14.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped Matrix MeasureTheory NNReal

namespace MeasureTheory

/-- Split a Gaussian coordinate into two independent parts and integrate out the second with
its marks. The squared coefficients may be zero. -/
theorem integral_pi_tilted_prod_gaussianReal_eq_integral_fst_of_sq_eq_add
    {A R F : Type*} [MeasurableSpace A] [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure A} [SigmaFinite μ]
    {E : A → ℝ} (hE : Integrable (fun x => Real.exp (E x)) μ)
    {s : A → ℝ} (hs : Measurable s) {u : ℝ → ℝ} (hu : Measurable u)
    {U : ℝ} (hU : ∀ z, u z ≤ U)
    {f : (R → A) → F} (hf : StronglyMeasurable f)
    (hfi : Integrable (fun x : R → A => (∏ r, Real.exp (E (x r))) • f x)
      (Measure.pi fun _ : R => μ))
    {g : R → ℝ → ℝ} (hg : ∀ r, Measurable (g r)) {C : ℝ} (hC : ∀ r z, |g r z| ≤ C)
    {a b c : ℝ} (hvar : c ^ 2 = a ^ 2 + b ^ 2) :
    ∫ σ : R → A × ℝ, (∏ r, g r (s (σ r).1 + c * (σ r).2)) • f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R =>
          (μ.prod (gaussianReal 0 1)).tilted fun p => E p.1 + u (s p.1 + c * p.2)) =
      ∫ σ : R → A × ℝ, (∏ r, (∫ z, g r (s (σ r).1 + a * (σ r).2 + b * z) *
          Real.exp (u (s (σ r).1 + a * (σ r).2 + b * z)) ∂(gaussianReal 0 1)) /
            ∫ z, Real.exp (u (s (σ r).1 + a * (σ r).2 + b * z)) ∂(gaussianReal 0 1)) •
              f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted fun p => E p.1 +
          Real.log (∫ z, Real.exp (u (s p.1 + a * p.2 + b * z)) ∂(gaussianReal 0 1))) := by
  let γ := gaussianReal 0 1
  let W (y : ℝ) := ∫ z, Real.exp (u (y + b * z)) ∂γ
  let G (r : R) (y : ℝ) := (∫ z, g r (y + b * z) * Real.exp (u (y + b * z)) ∂γ) / W y
  have hm (d : ℝ) : Measurable (d * · : ℝ → ℝ) := measurable_id.const_mul d
  have hconv : γ.map (a * ·) ∗ γ.map (b * ·) = γ.map (c * ·) := by
    simp only [γ, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, mul_zero, mul_one,
      add_zero]
    exact congrArg (gaussianReal 0) (NNReal.eq hvar.symm)
  have hEm : AEMeasurable E μ := Real.aemeasurable_of_aemeasurable_exp hE.aemeasurable
  have hWm : Measurable W := measurable_integral_exp_comp_add_gaussianReal hu measurable_id b
  have hGm (r : R) : Measurable (G r) :=
    measurable_integral_mul_exp_comp_add_div hu (hg r) (a := id) measurable_id b
  have hsplit := integral_pi_tilted_prod_conv_eq_integral_fst
    (γ.map (a * ·)) (γ.map (b * ·)) hE hs hu hU hf hfi hg hC
  have hW (y : ℝ) : (∫ z, Real.exp (u (y + z)) ∂γ.map (b * ·)) = W y :=
    integral_map (hm b).aemeasurable (hu.comp (measurable_id.const_add y)).exp.aestronglyMeasurable
  have hG (r : R) (y : ℝ) : (∫ z, g r (y + z) * Real.exp (u (y + z)) ∂γ.map (b * ·)) =
      ∫ z, g r (y + b * z) * Real.exp (u (y + b * z)) ∂γ :=
    integral_map (hm b).aemeasurable
      (((hg r).mul hu.exp).comp (measurable_id.const_add y)).aestronglyMeasurable
  simp_rw [hconv, hG, hW] at hsplit
  exact (integral_pi_tilted_prod_map_add (hm c) hEm hs hu hf hg).trans (hsplit.trans
    (integral_pi_tilted_prod_map_add (hm a) hEm hs (Real.measurable_log.comp hWm) hf hGm).symm)

end MeasureTheory

namespace ProbabilityTheory

/-- At time `A * w`, the two extra common Gaussian coordinates in the rescaled path may
be absorbed into its original common coordinate. The change of law is independent of the
spin coefficients and also works when the common variance is zero. -/
theorem exists_measurePreserving_sqrt_path_split_common (K : Type*) [Fintype K]
    {A w : ℝ} (hA₀ : 0 ≤ A) (hA₁ : A < 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    ∃ T : (((K ⊕ Unit) ⊕ Fin 2) → ℝ) → ((K ⊕ Unit) → ℝ),
      MeasurePreserving T
        (Measure.pi fun _ : (K ⊕ Unit) ⊕ Fin 2 => gaussianReal 0 1)
        (Measure.pi fun _ : K ⊕ Unit => gaussianReal 0 1) ∧
      ∀ (x : K → ℝ) (q : ℝ) (ω : ((K ⊕ Unit) ⊕ Fin 2) → ℝ),
        Real.sqrt w * (Sum.elim (Real.sqrt A • Sum.elim x (0 : Unit → ℝ))
              ![Real.sqrt (1 - A) * Real.sqrt q, 0] ⬝ᵥ ω) +
            Real.sqrt (1 - w) * (Sum.elim (Real.sqrt A • Sum.elim (0 : K → ℝ)
              (fun _ => Real.sqrt q)) ![0, Real.sqrt (1 - A) * Real.sqrt q] ⬝ᵥ ω) =
          Real.sqrt (A * w) * (x ⬝ᵥ fun i => T ω (Sum.inl i)) +
            Real.sqrt (1 - A * w) * Real.sqrt q * T ω (Sum.inr ()) := by
  have hA : 0 ≤ 1 - A := sub_nonneg.2 hA₁.le
  have hw : 0 ≤ 1 - w := sub_nonneg.2 hw₁
  have hv : 0 < 1 - A * w := sub_pos.2
    ((mul_le_of_le_one_right hA₀ hw₁).trans_lt hA₁)
  let d : Unit ⊕ Fin 2 → ℝ :=
    Sum.elim (fun _ => Real.sqrt (1 - w) * Real.sqrt A)
      ![Real.sqrt w * Real.sqrt (1 - A), Real.sqrt (1 - w) * Real.sqrt (1 - A)]
  have hd : d ⬝ᵥ d = 1 - A * w := by
    simp only [d, sumElim_dotProduct_sumElim]
    simp only [dotProduct, Fintype.sum_unique, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← pow_two, ← pow_two, ← pow_two]
    simp only [mul_pow, Real.sq_sqrt hw, Real.sq_sqrt hA₀, Real.sq_sqrt hw₀, Real.sq_sqrt hA]
    ring
  obtain ⟨T, hT, hinl, hinr⟩ :=
    exists_measurePreserving_sqrt_mul_eq_dotProduct_inr (K := K) hv hd
  let e := MeasurableEquiv.piCongrLeft (fun _ : K ⊕ (Unit ⊕ Fin 2) => ℝ)
    (Equiv.sumAssoc K Unit (Fin 2))
  refine ⟨fun ω => T (e ω), ?_, ?_⟩
  · exact hT.comp (measurePreserving_piCongrLeft (fun _ : K ⊕ (Unit ⊕ Fin 2) => gaussianReal 0 1)
      (Equiv.sumAssoc K Unit (Fin 2)))
  · intro x q ω
    let z : Unit ⊕ Fin 2 → ℝ :=
      Sum.elim (fun _ => ω (Sum.inl (Sum.inr ()))) (fun j => ω (Sum.inr j))
    have hz : Real.sqrt (1 - A * w) * T (e ω) (Sum.inr ()) = d ⬝ᵥ z :=
      (hinr (e ω)).trans (congrArg (d ⬝ᵥ ·) (funext fun i => by rcases i with i | j <;> rfl))
    have hx : (fun i => T (e ω) (Sum.inl i)) = fun i => ω (Sum.inl (Sum.inl i)) :=
      funext fun i => hinl (e ω) i
    have hsqrt : Real.sqrt (A * w) = Real.sqrt A * Real.sqrt w := Real.sqrt_mul hA₀ w
    rw [hx, hsqrt, mul_right_comm (Real.sqrt (1 - A * w)), hz]
    have hω : ω = Sum.elim (Sum.elim (fun i => ω (Sum.inl (Sum.inl i)))
        (fun i => ω (Sum.inl (Sum.inr i)))) (fun i => ω (Sum.inr i)) := by
      funext i
      rcases i with (i | i) | i <;> rfl
    conv_lhs => rw [hω]
    simp only [d, z, sumElim_dotProduct_sumElim,
      smul_dotProduct, smul_eq_mul, zero_dotProduct]
    simp only [dotProduct, Fintype.sum_unique, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
    ring

end ProbabilityTheory

namespace MeasureTheory

/-- The marked replica average on the path at time `A * w` can be evaluated on a path at time
`w` with a fixed Gaussian smoothing and two extra common coordinates. The field coefficients
of the latter path are suitable for the square-root path derivative formula. -/
theorem integral_integral_pi_tilted_prod_gaussianReal_sqrt_eq_split
    {D K R : Type*} [MeasurableSpace D] [Fintype K] [Fintype R]
    {μ : Measure D} [SigmaFinite μ]
    {E : D → ℝ} (hE : Integrable (fun x => Real.exp (E x)) μ) (hEm : Measurable E)
    (X : D → K → ℝ) (hX : ∀ i, Measurable (fun x => X x i))
    {u : ℝ → ℝ} (hu : Measurable u) {U : ℝ} (hU : ∀ x, u x ≤ U)
    {f : (R → D) → ℝ} (hf : Measurable f)
    (hfi : Integrable (fun x : R → D => (∏ r, Real.exp (E (x r))) * f x)
      (Measure.pi fun _ : R => μ))
    {g : R → ℝ → ℝ} (hg : ∀ r, Measurable (g r)) {C : ℝ} (hC : ∀ r z, |g r z| ≤ C)
    (q : ℝ) {δ A w : ℝ} (hδ : 0 ≤ δ)
    (hA₀ : 0 ≤ A) (hA₁ : A < 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    {W : ℝ → ℝ} (hW : W = fun y =>
      ∫ z, Real.exp (u (y + Real.sqrt ((1 - A) * δ) * z)) ∂(gaussianReal 0 1))
    {S : (K ⊕ Unit → ℝ) → D × ℝ → ℝ} (hS : S = fun ω p =>
      Real.sqrt (A * w) * (X p.1 ⬝ᵥ fun i => ω (Sum.inl i)) +
        Real.sqrt (1 - A * w) * Real.sqrt q * ω (Sum.inr ()) +
          Real.sqrt (1 - A * w) * Real.sqrt δ * p.2)
    {S' : ((K ⊕ Unit) ⊕ Fin 2 → ℝ) → D × ℝ → ℝ} (hS' : S' = fun ω p =>
      Real.sqrt w * (Sum.elim (Real.sqrt A • Sum.elim (X p.1) (0 : Unit → ℝ))
          ![Real.sqrt (1 - A) * Real.sqrt q, 0] ⬝ᵥ ω) +
        Real.sqrt (1 - w) * (Sum.elim (Real.sqrt A • Sum.elim (0 : K → ℝ) (fun _ => Real.sqrt q))
          ![0, Real.sqrt (1 - A) * Real.sqrt q] ⬝ᵥ ω + Real.sqrt (A * δ) * p.2)) :
    ∫ ω, ∫ σ : R → D × ℝ, f (fun r => (σ r).1) * ∏ r, g r (S ω (σ r))
        ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted fun p => E p.1 + u (S ω p))
        ∂(Measure.pi fun _ : K ⊕ Unit => gaussianReal 0 1) =
      ∫ ω, ∫ σ : R → D × ℝ, f (fun r => (σ r).1) * ∏ r,
          (∫ z, g r (S' ω (σ r) + Real.sqrt ((1 - A) * δ) * z) *
            Real.exp (u (S' ω (σ r) + Real.sqrt ((1 - A) * δ) * z)) ∂(gaussianReal 0 1)) /
              W (S' ω (σ r))
        ∂(Measure.pi fun _ : R =>
          (μ.prod (gaussianReal 0 1)).tilted fun p => E p.1 + Real.log (W (S' ω p)))
        ∂(Measure.pi fun _ : (K ⊕ Unit) ⊕ Fin 2 => gaussianReal 0 1) := by
  subst hW hS
  let b := Real.sqrt ((1 - A) * δ)
  let W (y : ℝ) := ∫ z, Real.exp (u (y + b * z)) ∂(gaussianReal 0 1)
  let G (r : R) (y : ℝ) :=
    (∫ z, g r (y + b * z) * Real.exp (u (y + b * z)) ∂(gaussianReal 0 1)) / W y
  let a := Real.sqrt (1 - w) * Real.sqrt (A * δ)
  let c := Real.sqrt (1 - A * w) * Real.sqrt δ
  let SC (ω : K ⊕ Unit → ℝ) (x : D) :=
    Real.sqrt (A * w) * (X x ⬝ᵥ fun i => ω (Sum.inl i)) +
      Real.sqrt (1 - A * w) * Real.sqrt q * ω (Sum.inr ())
  let Sₐ (ω : K ⊕ Unit → ℝ) (p : D × ℝ) := SC ω p.1 + a * p.2
  have hvar : c ^ 2 = a ^ 2 + b ^ 2 := by
    simp only [a, b, c, mul_pow, Real.sq_sqrt hδ,
      Real.sq_sqrt (sub_nonneg.2 ((mul_le_of_le_one_right hA₀ hw₁).trans hA₁.le)),
      Real.sq_sqrt (sub_nonneg.2 hw₁), Real.sq_sqrt (mul_nonneg hA₀ hδ),
      Real.sq_sqrt (mul_nonneg (sub_nonneg.2 hA₁.le) hδ)]
    ring
  have hSC : Measurable (fun p : ((K ⊕ Unit) → ℝ) × D => SC p.1 p.2) :=
    (((Measurable.of_eval hX).comp measurable_snd).dotProduct
      (by fun_prop : Measurable fun p : ((K ⊕ Unit) → ℝ) × D => fun i => p.1 (Sum.inl i))
        |>.const_mul _).add (((measurable_pi_apply _).comp measurable_fst).const_mul _)
  have hsplit (ω : K ⊕ Unit → ℝ) :=
    integral_pi_tilted_prod_gaussianReal_eq_integral_fst_of_sq_eq_add hE
      (hSC.comp measurable_prodMk_left : Measurable (SC ω)) hu hU hf.stronglyMeasurable
      (by simpa only [smul_eq_mul] using hfi) hg hC hvar
  simp only [smul_eq_mul, mul_comm _ (f _)] at hsplit
  obtain ⟨T, hT, hfield⟩ := exists_measurePreserving_sqrt_path_split_common K hA₀ hA₁ hw₀ hw₁
  let F (ω : K ⊕ Unit → ℝ) :=
    ∫ σ : R → D × ℝ, f (fun r => (σ r).1) * ∏ r, G r (Sₐ ω (σ r))
      ∂(Measure.pi fun _ : R =>
        (μ.prod (gaussianReal 0 1)).tilted fun p => E p.1 + Real.log (W (Sₐ ω p)))
  have hSₐ : Measurable (fun p : ((K ⊕ Unit) → ℝ) × (D × ℝ) => Sₐ p.1 p.2) :=
    (hSC.comp (measurable_fst.prodMk measurable_snd.fst)).add (measurable_snd.snd.const_mul a)
  have hWm : Measurable W := measurable_integral_exp_comp_add_gaussianReal hu measurable_id b
  have hG (r : R) : Measurable (G r) :=
    measurable_integral_mul_exp_comp_add_div hu (hg r) (a := id) measurable_id b
  have hF : Measurable F :=
    measurable_integral_pi_tilted
      ((hEm.comp measurable_snd.fst).add ((Real.measurable_log.comp hWm).comp hSₐ))
      ((hf.comp (Measurable.of_eval fun r => measurable_fst.comp
        ((measurable_pi_apply r).comp measurable_snd))).mul
        (Finset.measurable_prod _ fun r _ => (hG r).comp (hSₐ.comp
          (f := fun p : (K ⊕ Unit → ℝ) × (R → D × ℝ) => (p.1, p.2 r)) (by fun_prop))))
  refine (integral_congr_ae (ae_of_all _ hsplit)).trans
    ((hT.integral_comp_of_aestronglyMeasurable hF.aestronglyMeasurable).symm.trans
      (integral_congr_ae (ae_of_all _ fun ω => ?_)))
  have hT' (p : D × ℝ) : S' ω p = Sₐ (T ω) p := by
    simp only [hS', Sₐ, SC, a, ← hfield (X p.1) q ω]
    ring
  simp only [F, G, W, b, hT']

end MeasureTheory

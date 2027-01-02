/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityCovariance
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedFDerivPiProd
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.NegativeMoment
import LeanMachineLearning.SpinGlasses.Perceptron.CavityConstraint.DerivativeBound
import LeanMachineLearning.SpinGlasses.Perceptron.CavityConstraint.Interpolation
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The ratio of the cavity in `M`, by squaring into twelve replicas

The derivative of an average along the interpolation (9.73) is a combination of ratios
`X / Z ^ 6`, where `X` is an average over six replicas of a product of derivatives of `exp ∘ u`
and `Z` is the average of `exp ∘ u` of one replica. The Cauchy–Schwarz inequality separates `X`
from `Z`. The square of `X` is an average over twelve replicas, whose mean over the Gaussians is
bounded by the size of `exp ∘ u` itself (Talagrand, *Mean Field Models for Spin Glasses*,
Volume II, (9.77)–(9.86)).
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace Nat Matrix

namespace SpinGlasses

variable {N M : ℕ} {t v q : ℝ}

/-- The standard Gaussian law of the shared variables of the fields. -/
local notation "Γ[" N "]" => Measure.pi fun _ : (Fin N ⊕ Unit) ⊕ Unit => gaussianReal 0 1

/-- The standard Gaussian law of the two noises of one replica. -/
local notation "γ₂" => Measure.pi fun _ : Fin 2 => gaussianReal 0 1

/-- The field (9.73) of a replica in the state `a`, for the shared variables `w` and the noises
`y`. -/
local notation "S[" N ", " t ", " v ", " q "; " w ", " a ", " y "]" =>
  √v * (cavityCoef N t (Prod.fst a) ⬝ᵥ (fun i => w (Sum.inl i)) + √((1 - t) / (N + 1)) * y 0) +
    √(1 - v) * (√q * w (Sum.inr ()) + √(1 - q) * y 1)

/-- **The fields of the replicas as linear forms in one Gaussian vector.** -/
private theorem integral_cavity_fields {κ R : Type*} [Fintype κ] [Fintype R] [DecidableEq R]
    (a : R → κ → ℝ) (b c e : ℝ) {Ψ : (R → ℝ) → ℝ} (hΨ : Measurable Ψ) :
    ∫ p : (κ ⊕ Unit → ℝ) × (R → Fin 2 → ℝ), Ψ (fun l => a l ⬝ᵥ (fun i => p.1 (.inl i)) +
        b * p.1 (.inr ()) + c * p.2 l 0 + e * p.2 l 1)
        ∂(Measure.pi fun _ : κ ⊕ Unit => gaussianReal 0 1).prod
          (Measure.pi fun _ : R => γ₂) =
      ∫ g, Ψ (fun l => ⟪WithLp.toLp 2 (cavityVec (a l) b c e l), g⟫)
        ∂stdGaussian (EuclideanSpace ℝ (κ ⊕ (Unit ⊕ (R ⊕ R)))) := by
  have h2 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ R (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)).comp (measurePreserving_pi (fun _ : R => γ₂)
      (fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1))
      fun _ => measurePreserving_piFinTwo fun _ => gaussianReal 0 1)
  have h3 := (measurePreserving_sumPiEquivProdPi_symm
    fun _ : R ⊕ R => gaussianReal 0 1).comp h2
  have h1 := measurePreserving_sumPiEquivProdPi fun _ : κ ⊕ Unit => gaussianReal 0 1
  have h4 := (measurePreserving_prodAssoc _ _ _).comp (h1.prod h3)
  have h5 := (measurePreserving_sumPiEquivProdPi_symm
    fun _ : Unit ⊕ (R ⊕ R) => gaussianReal 0 1).comp (.id _)
  have h6 := ((MeasurePreserving.id _).prod h5).comp h4
  have h := (measurePreserving_sumPiEquivProdPi_symm
    fun _ : κ ⊕ (Unit ⊕ (R ⊕ R)) => gaussianReal 0 1).comp h6
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by
    refine (hΨ.comp (Measurable.of_eval fun l => ?_)).aestronglyMeasurable
    exact (continuous_const.inner continuous_id).measurable), ← h.map_eq,
    integral_map h.measurable.aemeasurable (by
      refine (hΨ.comp (Measurable.of_eval fun l => ?_)).aestronglyMeasurable
      exact ((continuous_const.inner continuous_id).comp (PiLp.continuous_toLp 2 _)).measurable)]
  refine integral_congr_ae (ae_of_all _ fun p => congrArg Ψ (funext fun l => ?_))
  simp [PiLp.inner_apply, cavityVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply,
    mul_comm, add_assoc, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.prodAssoc,
    MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.piFinTwo]

private theorem measurable_cavity_field (t v q : ℝ) :
    Measurable fun p : (((Fin N ⊕ Unit) ⊕ Unit → ℝ) × SmartPathState N M) × (Fin 2 → ℝ) =>
      S[N, t, v, q; p.1.1, p.1.2, p.2] := by
  have h (i) : Measurable fun a : SmartPathState N M => cavityCoef N t a.1 i :=
    (measurable_of_finite fun s : PerceptronSpin N => cavityCoef N t s i).comp measurable_fst
  simp only [dotProduct]
  fun_prop

/-- A product of derivatives of `exp ∘ u` is controlled by the product of the values. -/
private theorem abs_prod_iteratedDeriv_exp_le {κ : Type*} [Fintype κ] {u : ℝ → ℝ} {D : ℝ}
    (hd : ∀ j ≤ 3, ∀ x, |iteratedDeriv j (fun y => exp (u y)) x| ≤ D ^ j * exp (u x))
    {c : κ → ℕ} (hc : ∀ r, c r ≤ 3) (s : κ → ℝ) :
    |∏ r, iteratedDeriv (c r) (fun y => exp (u y)) (s r)| ≤
      D ^ (∑ r, c r) * ∏ r, exp (u (s r)) := by
  rw [abs_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hd _ (hc r) _

/-- The average over the noises and the replicas of a product over the replicas factorizes. -/
private theorem integral_integral_prod_exp {κ : Type*} [Fintype κ] {u : ℝ → ℝ}
    (ρ : Measure (SmartPathState N M)) [SigmaFinite ρ] (w : (Fin N ⊕ Unit) ⊕ Unit → ℝ) :
    ∫ a, ∫ y, ∏ r : κ, exp (u (S[N, t, v, q; w, a r, y r]))
        ∂(Measure.pi fun _ : κ => γ₂) ∂(Measure.pi fun _ : κ => ρ) =
      (∫ a, ∫ y, exp (u (S[N, t, v, q; w, a, y])) ∂γ₂ ∂ρ) ^ Fintype.card κ := by
  rw [← card_univ, ← prod_const, ← integral_fintype_prod_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := κ)
    (fun (r : κ) (y : Fin 2 → ℝ) => exp (u (S[N, t, v, q; w, a r, y])))
    (μ := fun _ => γ₂)

/-- **The fields of fixed replicas, averaged over all the Gaussians.** -/
private theorem integral_integral_field_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : κ → SmartPathState N M) {V : (κ → ℝ) → ℝ} (hV : Measurable V) {C : ℝ}
    (hC : ∀ s, |V s| ≤ C) :
    ∫ w, ∫ y, V (fun l => S[N, t, v, q; w, a l, y l]) ∂(Measure.pi fun _ : κ => γ₂) ∂Γ[N] =
      ∫ g, V (fun l => ⟪WithLp.toLp 2 (cavityVec (√v • cavityCoef N t (a l).1) (√(1 - v) * √q)
          (√v * √((1 - t) / (N + 1))) (√(1 - v) * √(1 - q)) l), g⟫)
        ∂stdGaussian (EuclideanSpace ℝ ((Fin N ⊕ Unit) ⊕ (Unit ⊕ (κ ⊕ κ)))) := by
  have hSa : Measurable fun p : ((Fin N ⊕ Unit) ⊕ Unit → ℝ) × (κ → Fin 2 → ℝ) =>
      fun l => S[N, t, v, q; p.1, a l, p.2 l] :=
    Measurable.of_eval fun l => (measurable_cavity_field t v q).comp
      (f := fun p : ((Fin N ⊕ Unit) ⊕ Unit → ℝ) × (κ → Fin 2 → ℝ) => ((p.1, a l), p.2 l))
      (by fun_prop)
  have h := integral_cavity_fields (fun l => √v • cavityCoef N t (a l).1) (√(1 - v) * √q)
    (√v * √((1 - t) / (N + 1))) (√(1 - v) * √(1 - q)) (Ψ := V) hV
  refine Eq.trans ?_ h
  have hint : Integrable (fun p : ((Fin N ⊕ Unit) ⊕ Unit → ℝ) × (κ → Fin 2 → ℝ) =>
      V (fun l => S[N, t, v, q; p.1, a l, p.2 l])) (Γ[N].prod (Measure.pi fun _ : κ => γ₂)) :=
    .of_bound (hV.comp hSa).aestronglyMeasurable C (ae_of_all _ fun p => hC _)
  refine (integral_prod _ hint).symm.trans
    (integral_congr_ae (ae_of_all _ fun p => congrArg V (funext fun l => ?_)))
  rw [smul_dotProduct, smul_eq_mul]
  ring

/-- **The mean over the shared variables of an average over the replicas and the noises** is the
mean over one Gaussian vector of an average over the replicas. -/
private theorem integral_replica_noise_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Measure (SmartPathState N M)) [IsProbabilityMeasure ρ]
    {f : (κ → SmartPathState N M) → ℝ} (hf : Measurable f) {F : ℝ} (hF : ∀ a, |f a| ≤ F)
    {V : (κ → ℝ) → ℝ} (hV : Measurable V) {C : ℝ} (hC : ∀ s, |V s| ≤ C) :
    ∫ w, ∫ a, f a * ∫ y, V (fun l => S[N, t, v, q; w, a l, y l])
        ∂(Measure.pi fun _ : κ => γ₂) ∂(Measure.pi fun _ : κ => ρ) ∂Γ[N] =
      ∫ g, ∫ a, f a * V (fun l => ⟪WithLp.toLp 2 (cavityVec (√v • cavityCoef N t (a l).1)
          (√(1 - v) * √q) (√v * √((1 - t) / (N + 1))) (√(1 - v) * √(1 - q)) l), g⟫)
        ∂(Measure.pi fun _ : κ => ρ)
        ∂stdGaussian (EuclideanSpace ℝ ((Fin N ⊕ Unit) ⊕ (Unit ⊕ (κ ⊕ κ)))) := by
  have hF0 (a) : 0 ≤ F := (abs_nonneg _).trans (hF a)
  have hbound (a : κ → SmartPathState N M) (s : κ → ℝ) : ‖f a * V s‖ ≤ F * C := by
    rw [norm_mul]
    exact mul_le_mul (hF a) (hC s) (abs_nonneg _) (hF0 a)
  have hS : Measurable fun p : (((Fin N ⊕ Unit) ⊕ Unit → ℝ) × (κ → SmartPathState N M)) ×
      (κ → Fin 2 → ℝ) => fun l => S[N, t, v, q; p.1.1, p.1.2 l, p.2 l] :=
    Measurable.of_eval fun l => (measurable_cavity_field t v q).comp
      (f := fun p : (((Fin N ⊕ Unit) ⊕ Unit → ℝ) × (κ → SmartPathState N M)) × (κ → Fin 2 → ℝ) =>
        ((p.1.1, p.1.2 l), p.2 l)) (by fun_prop)
  have hleft : Integrable (Function.uncurry fun (w : (Fin N ⊕ Unit) ⊕ Unit → ℝ)
      (a : κ → SmartPathState N M) => ∫ y, f a * V (fun l => S[N, t, v, q; w, a l, y l])
        ∂(Measure.pi fun _ : κ => γ₂)) (Γ[N].prod (Measure.pi fun _ : κ => ρ)) := by
    refine .of_bound ?_ (F * C) (ae_of_all _ fun p => ?_)
    · refine (StronglyMeasurable.integral_prod_right' (f := fun p : (((Fin N ⊕ Unit) ⊕ Unit → ℝ) ×
        (κ → SmartPathState N M)) × (κ → Fin 2 → ℝ) => f p.1.2 *
        V (fun l => S[N, t, v, q; p.1.1, p.1.2 l, p.2 l])) ?_).aestronglyMeasurable
      exact ((hf.comp (by fun_prop)).mul (hV.comp hS)).stronglyMeasurable
    · refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => hbound _ _)).trans_eq ?_
      rw [probReal_univ, mul_one]
  have hx : Measurable fun a : κ → SmartPathState N M => fun l =>
      WithLp.toLp 2 (cavityVec (R := κ) (√v • cavityCoef N t (a l).1) (√(1 - v) * √q)
        (√v * √((1 - t) / (N + 1))) (√(1 - v) * √(1 - q)) l) := by
    have h : Measurable fun σs : κ → PerceptronSpin N => fun l =>
        WithLp.toLp 2 (cavityVec (R := κ) (√v • cavityCoef N t (σs l)) (√(1 - v) * √q)
          (√v * √((1 - t) / (N + 1))) (√(1 - v) * √(1 - q)) l) := measurable_of_finite _
    exact h.comp (Measurable.of_eval fun l => (measurable_pi_apply l).fst)
  have hright : Integrable (Function.uncurry fun
      (g : EuclideanSpace ℝ ((Fin N ⊕ Unit) ⊕ (Unit ⊕ (κ ⊕ κ))))
      (a : κ → SmartPathState N M) => f a * V (fun l => ⟪WithLp.toLp 2
        (cavityVec (√v • cavityCoef N t (a l).1) (√(1 - v) * √q) (√v * √((1 - t) / (N + 1)))
          (√(1 - v) * √(1 - q)) l), g⟫))
      ((stdGaussian _).prod (Measure.pi fun _ : κ => ρ)) := by
    refine .of_bound ?_ (F * C) (ae_of_all _ fun p => hbound _ _)
    refine ((hf.comp measurable_snd).mul (hV.comp (Measurable.of_eval fun l => ?_)))
      |>.aestronglyMeasurable
    exact continuous_inner.measurable2 ((measurable_pi_apply l).comp (hx.comp measurable_snd))
      measurable_fst
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hleft, integral_integral_swap hright]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  exact integral_integral_field_eq a (V := fun s => f a * V s) (hV.const_mul _)
    (C := F * C) fun s => hbound a s

/-- `TauCeti.integral_pi_sum_mul`, read over an index type in bijection with the sum. -/
private theorem integral_pi_mul_integral_pi {α κ E : Type*} [Fintype α] [Fintype κ]
    [MeasurableSpace E] (e : α ⊕ α ≃ κ) (μ : Measure E) [SigmaFinite μ] (F G : (α → E) → ℝ) :
    (∫ x, F x ∂Measure.pi fun _ : α => μ) * (∫ y, G y ∂Measure.pi fun _ : α => μ) =
      ∫ z, F (fun a => z (e (.inl a))) * G (fun a => z (e (.inr a)))
        ∂Measure.pi fun _ : κ => μ := by
  have h := (measurePreserving_piCongrLeft (fun _ : κ => μ) e).symm _
  rw [← TauCeti.integral_pi_sum_mul (fun _ : α ⊕ α => μ) F G]
  exact (h.integral_comp (MeasurableEquiv.measurableEmbedding _)
    fun z => F (fun a => z (.inl a)) * G (fun a => z (.inr a))).symm

/-- **The square of an average over replicas and noises**, Eq. (9.84): it is an average over two
independent copies of the replicas and of the noises. -/
private theorem sq_integral_integral_prod_eq {α κ A Y : Type*} [Fintype α] [Fintype κ]
    [MeasurableSpace A] [MeasurableSpace Y] (e : α ⊕ α ≃ κ) (ρ : Measure A) [SigmaFinite ρ]
    (ν : Measure Y) [SigmaFinite ν] (f : (α → A) → ℝ) (ψ : α → A → Y → ℝ) :
    (∫ a, f a * ∫ y, ∏ r, ψ r (a r) (y r) ∂(Measure.pi fun _ : α => ν)
        ∂(Measure.pi fun _ : α => ρ)) ^ 2 =
      ∫ a, f (fun r => a (e (.inl r))) * f (fun r => a (e (.inr r))) *
          ∫ y, ∏ m, ψ (Sum.elim id id (e.symm m)) (a m) (y m) ∂(Measure.pi fun _ : κ => ν)
        ∂(Measure.pi fun _ : κ => ρ) := by
  rw [sq, integral_pi_mul_integral_pi e ρ]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  rw [mul_mul_mul_comm, integral_pi_mul_integral_pi e ν]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp only [e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, id]

/-- A product of derivatives of `exp ∘ u`, of total order at most `n`, is at most `D ^ n`. -/
private theorem abs_prod_iteratedDeriv_exp_le_pow {κ : Type*} [Fintype κ] {u : ℝ → ℝ} {D : ℝ}
    (hu0 : ∀ y, u y ≤ 0) (hD : 1 ≤ D)
    (hd : ∀ j ≤ 3, ∀ x, |iteratedDeriv j (fun y => exp (u y)) x| ≤ D ^ j * exp (u x))
    {c : κ → ℕ} (hc : ∀ r, c r ≤ 3) {n : ℕ} (hn : ∑ r, c r ≤ n) (s : κ → ℝ) :
    |∏ r, iteratedDeriv (c r) (fun y => exp (u y)) (s r)| ≤ D ^ n := by
  refine (abs_prod_iteratedDeriv_exp_le hd hc s).trans ?_
  refine (mul_le_of_le_one_right (pow_nonneg (zero_le_one.trans hD) _) ?_).trans
    (pow_le_pow_right₀ hD hn)
  exact prod_le_one₀ (fun _ _ => (exp_pos _).le) fun _ _ => exp_le_one_iff.2 (hu0 _)

/-- The bound for derivatives of `V`, applied to `V` a product of derivatives of `exp ∘ u`. -/
private theorem abs_integral_prod_iteratedDeriv_le_of_forall {κ E S : Type*} [Fintype κ]
    [DecidableEq κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace S] {γ : Measure E} {μ : Measure S} {x : S → κ → E} {f : S → ℝ}
    {δ F a : ℝ} (hδ : 0 < δ)
    (H : ∀ (k : ℕ) (m : Fin k → κ) (V : (κ → ℝ) → ℝ), ContDiff ℝ k V →
      (∀ j ≤ k, ∃ C, ∀ y, ‖iteratedFDeriv ℝ j V y‖ ≤ C) → ∀ B D : ℝ, (∀ y, |V y| ≤ B) →
      (∀ y, |iteratedFDeriv ℝ k V y (fun i => Pi.single (m i) 1)| ≤ D) →
      |∫ g, ∫ s, f s * iteratedFDeriv ℝ k V (fun l => ⟪x s l, g⟫) (fun i => Pi.single (m i) 1)
          ∂μ ∂γ| ≤ √(k ! : ℝ) * δ⁻¹ ^ k * B * ∫ s, |f s| ∂μ + F * D * a)
    {u : ℝ → ℝ} (hu0 : ∀ y, u y ≤ 0) (hφ : ContDiff ℝ 8 (fun y => exp (u y)))
    (hb : ∀ j ≤ 8, ∃ C, ∀ x, |iteratedDeriv j (fun y => exp (u y)) x| ≤ C) {D : ℝ} (hD : 1 ≤ D)
    (hd : ∀ j ≤ 3, ∀ x, |iteratedDeriv j (fun y => exp (u y)) x| ≤ D ^ j * exp (u x))
    {c : κ → ℕ} (hc : ∀ r, c r ≤ 3) (hk : ∑ r, c r ≤ 8) :
    |∫ g, ∫ s, f s * ∏ r, iteratedDeriv (c r) (fun y => exp (u y)) ⟪x s r, g⟫ ∂μ ∂γ| ≤
      √(8 ! : ℝ) * max δ⁻¹ 1 ^ 8 * ∫ s, |f s| ∂μ + F * D ^ 8 * a := by
  obtain ⟨m, hm⟩ := exists_forall_iteratedFDeriv_prod_comp_apply_pi_single c
  have hle : ((∑ r, c r : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hk
  have hφk : ∀ _ : κ, ContDiff ℝ (∑ r, c r : ℕ) (fun y => exp (u y)) := fun _ => hφ.of_le hle
  have hm' := hm (fun _ y => exp (u y)) hφk
  have hbd := fun j (hj : j ≤ ∑ r, c r) => exists_forall_norm_iteratedFDeriv_prod_comp_apply_le
    hφk (fun _ i hi => hb i (hi.trans hk)) hj
  have h := H _ m (fun y => ∏ r, exp (u (y r)))
    (contDiff_prod fun r _ => (hφk r).comp (contDiff_pi.1 contDiff_id r))
    (fun j hj => hbd j hj) 1 (D ^ 8)
    (fun y => by
      rw [abs_of_nonneg (prod_nonneg fun _ _ => (exp_pos _).le)]
      exact prod_le_one₀ (fun _ _ => (exp_pos _).le) fun _ _ => exp_le_one_iff.2 (hu0 _))
    (fun y => by rw [hm']; exact abs_prod_iteratedDeriv_exp_le_pow hu0 hD hd hc hk y)
  simp only [hm', mul_one] at h
  refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun _ => abs_nonneg _)) _)
  refine mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le hk)) ?_
    (pow_nonneg (inv_nonneg.2 hδ.le) _) (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ (inv_nonneg.2 hδ.le) (le_max_left _ _) _).trans
    (pow_le_pow_right₀ (le_max_right _ _) hk)

/-- **The second moment of the numerator**, Eqs. (9.85) and (9.86): on a good disorder, the mean
over the shared variables of its square is at most the square of the average of `|f|`, up to an
exponentially small term. -/
private theorem exists_forall_integral_sq_replica_prod_le :
    ∃ ε C L : ℝ, 0 < ε ∧ 0 < C ∧ 0 < L ∧ ∀ (N M : ℕ) (u : ℝ → ℝ) (t τ v q : ℝ)
      (ω : SmartPathDisorder N M) (A : Finset (Fin N → ℤˣ)), N ≠ 0 → Measurable u →
      (∀ y, u y ≤ 0) → (∀ y, τ ≤ y → u y = 0) → 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 → q ≤ 1 / 2 →
      (∀ k, |ω.1.2 k| ≤ √(N + 1 : ℕ)) → M * exp (-((N + 1 : ℕ) / 2)) ≤ 1 / 2 →
      (∀ σ ∈ A, ∀ k, τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ)) →
      2 ^ N * exp (-(ε * N)) ≤ A.card →
      ContDiff ℝ 8 (fun y => exp (u y)) →
      (∀ j ≤ 8, ∃ C, ∀ x, |iteratedDeriv j (fun y => exp (u y)) x| ≤ C) → ∀ D : ℝ, 1 ≤ D →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j (fun y => exp (u y)) x| ≤ D ^ j * exp (u x)) →
      ∀ c : Fin 6 → ℕ, (∀ r, c r ≤ 3) → ∑ r, c r ≤ 4 →
      ∀ f : (Fin 6 → SmartPathState N M) → ℝ, Measurable f → ∀ F : ℝ, (∀ a, |f a| ≤ F) →
        let ρ := (smartPathBase N M).tilted (smartPathEnergy u t ω)
        ∫ w, (∫ a, f a * ∫ y, ∏ r, iteratedDeriv (c r) (fun x => exp (u x))
              (S[N, t, v, q; w, a r, y r]) ∂(Measure.pi fun _ : Fin 6 => γ₂)
            ∂(Measure.pi fun _ : Fin 6 => ρ)) ^ 2 ∂Γ[N] ≤
          C * (∫ a, |f a| ∂(Measure.pi fun _ : Fin 6 => ρ)) ^ 2 +
            F ^ 2 * D ^ 8 * (L * exp (-(N / L))) := by
  obtain ⟨ε, δ, L, hε, hδ, hL, H⟩ := exists_forall_abs_integral_replica_iteratedFDeriv_le 11
  set R : ℝ := max δ⁻¹ 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  refine ⟨ε, √(8 ! : ℝ) * R ^ 8, L, hε, by positivity, hL, ?_⟩
  intro N M u t τ v q ω A hN hu hu0 huτ ht0 ht1 hv0 hv1 hq hg hM hA hAc hφ hb D hD hd c hc hc4
    f hf F hF ρ
  have : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_tilted (integrable_exp_perceptron_smart_path_energy hu hu0 ω t)
  set e : Fin 6 ⊕ Fin 6 ≃ Fin (11 + 1) := finSumFinEquiv with he
  set c' : Fin (11 + 1) → ℕ := fun m => c (Sum.elim id id (e.symm m)) with hc'
  have hc'3 (m) : c' m ≤ 3 := hc _
  have hk : ∑ m, c' m ≤ 8 := by
    have h : ∑ m, c' m = ∑ r, c r + ∑ r, c r := by
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp only [hc', e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, id]
    omega
  have h := abs_integral_prod_iteratedDeriv_le_of_forall (a := L * exp (-(N / L))) (F := F ^ 2) hδ
    (fun k m V hV hbV B D' hB hD' => H N M u t τ v q ω A hN hu hu0 huτ ht0 ht1 hv0 hv1 hq hg hM
      hA hAc k m V hV hbV B D' hB hD'
      (fun a => f (fun r => a (e (.inl r))) * f (fun r => a (e (.inr r))))
      ((hf.comp (by fun_prop)).mul (hf.comp (by fun_prop))) (F ^ 2) fun a => by
        rw [abs_mul, sq]
        exact mul_le_mul (hF _) (hF _) (abs_nonneg _) ((abs_nonneg _).trans (hF fun _ => (1, 0))))
    hu0 hφ hb hD hd hc'3 hk
  have habs : ∫ a, |f (fun r => a (e (.inl r))) * f (fun r => a (e (.inr r)))|
      ∂(Measure.pi fun _ => ρ) = (∫ a, |f a| ∂(Measure.pi fun _ : Fin 6 => ρ)) ^ 2 := by
    rw [sq, integral_pi_mul_integral_pi e ρ]
    simp only [abs_mul]
  rw [habs] at h
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
  have hV : Measurable fun s : Fin (11 + 1) → ℝ =>
      ∏ m, iteratedDeriv (c' m) (fun y => exp (u y)) (s m) :=
    measurable_prod _ fun m _ => ((hφ.continuous_iteratedDeriv _ (by
      exact_mod_cast (hc'3 m).trans (by norm_num))).measurable).comp (measurable_pi_apply m)
  rw [← integral_replica_noise_eq ρ (F := F ^ 2) (C := D ^ 8)
    (f := fun a => f (fun r => a (e (.inl r))) * f (fun r => a (e (.inr r))))
    ((hf.comp (by fun_prop)).mul (hf.comp (by fun_prop))) _ hV
    (abs_prod_iteratedDeriv_exp_le_pow hu0 hD hd hc'3 hk)]
  · refine integral_congr_ae (ae_of_all _ fun w => ?_)
    exact sq_integral_integral_prod_eq e ρ γ₂ f
      (fun r a y => iteratedDeriv (c r) (fun x => exp (u x)) (S[N, t, v, q; w, a, y]))
  · intro a
    rw [abs_mul, sq]
    exact mul_le_mul (hF _) (hF _) (abs_nonneg _) ((abs_nonneg _).trans (hF fun _ => (1, 0)))

/-- The integrand `exp ∘ u` of the average of one replica is integrable. -/
private theorem integrable_exp_field {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ y, u y ≤ 0)
    (ρ : Measure (SmartPathState N M)) [IsProbabilityMeasure ρ]
    (w : (Fin N ⊕ Unit) ⊕ Unit → ℝ) :
    Integrable (fun p : SmartPathState N M × (Fin 2 → ℝ) =>
      exp (u (S[N, t, v, q; w, p.1, p.2]))) (ρ.prod γ₂) :=
  .of_bound (hu.comp ((measurable_cavity_field t v q).comp (f := fun p : SmartPathState N M ×
      (Fin 2 → ℝ) => ((w, p.1), p.2)) (by fun_prop))).exp.aestronglyMeasurable 1
    (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2 (hu0 _))

/-- **The numerator is controlled by the power of the denominator**, Eq. (9.78). -/
private theorem abs_integral_replica_prod_le_pow {κ : Type*} [Fintype κ] {u : ℝ → ℝ}
    (hu : Measurable u) (hu0 : ∀ y, u y ≤ 0) {D : ℝ} (hD : 1 ≤ D)
    (hd : ∀ j ≤ 3, ∀ x, |iteratedDeriv j (fun y => exp (u y)) x| ≤ D ^ j * exp (u x))
    {c : κ → ℕ} (hc : ∀ r, c r ≤ 3) {n : ℕ} (hn : ∑ r, c r ≤ n)
    (ρ : Measure (SmartPathState N M)) [IsProbabilityMeasure ρ]
    {f : (κ → SmartPathState N M) → ℝ} {F : ℝ} (hF : ∀ a, |f a| ≤ F)
    (w : (Fin N ⊕ Unit) ⊕ Unit → ℝ) :
    |∫ a, f a * ∫ y, ∏ r, iteratedDeriv (c r) (fun x => exp (u x)) (S[N, t, v, q; w, a r, y r])
        ∂(Measure.pi fun _ : κ => γ₂) ∂(Measure.pi fun _ : κ => ρ)| ≤
      F * D ^ n * (∫ a, ∫ y, exp (u (S[N, t, v, q; w, a, y])) ∂γ₂ ∂ρ) ^ Fintype.card κ := by
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF fun _ => (1, 0))
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hm : Measurable fun p : (κ → SmartPathState N M) × (κ → Fin 2 → ℝ) =>
      ∏ r, exp (u (S[N, t, v, q; w, p.1 r, p.2 r])) :=
    measurable_prod _ fun r _ => (hu.comp ((measurable_cavity_field t v q).comp
      (f := fun p : (κ → SmartPathState N M) × (κ → Fin 2 → ℝ) => ((w, p.1 r), p.2 r))
      (by fun_prop))).exp
  have h1 (a : κ → SmartPathState N M) (y : κ → Fin 2 → ℝ) :
      ‖∏ r, exp (u (S[N, t, v, q; w, a r, y r]))‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (prod_nonneg fun _ _ => (exp_pos _).le)]
    exact prod_le_one₀ (fun _ _ => (exp_pos _).le) fun _ _ => exp_le_one_iff.2 (hu0 _)
  have hint (a : κ → SmartPathState N M) : Integrable (fun y : κ → Fin 2 → ℝ =>
      ∏ r, exp (u (S[N, t, v, q; w, a r, y r]))) (Measure.pi fun _ => γ₂) :=
    .of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable 1 (ae_of_all _ (h1 a))
  have hint' : Integrable (fun a : κ → SmartPathState N M => ∫ y, ∏ r,
      exp (u (S[N, t, v, q; w, a r, y r])) ∂(Measure.pi fun _ : κ => γ₂))
      (Measure.pi fun _ => ρ) := by
    refine .of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 1
      (ae_of_all _ fun a => (norm_integral_le_of_norm_le_const (ae_of_all _ (h1 a))).trans_eq ?_)
    rw [probReal_univ, mul_one]
  rw [← integral_integral_prod_exp ρ w, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hint'.const_mul _) (ae_of_all _ fun a => ?_)
  rw [norm_mul, mul_assoc, ← integral_const_mul (D ^ n)]
  refine mul_le_mul (hF a) (norm_integral_le_of_norm_le ((hint a).const_mul _)
    (ae_of_all _ fun y => ?_)) (norm_nonneg _) hF0
  exact (abs_prod_iteratedDeriv_exp_le hd hc _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hD hn) (prod_nonneg fun _ _ => (exp_pos _).le))

/-- **Eq. (9.81), in the variables of the fields of the replicas.** -/
private theorem exists_forall_integral_max_field_average_le :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ (N M : ℕ) (u : ℝ → ℝ) (t τ v q : ℝ)
      (ω : SmartPathDisorder N M) (A : Finset (Fin N → ℤˣ)), N ≠ 0 → Measurable u →
      (∀ y, u y ≤ 0) → (∀ y, τ ≤ y → u y = 0) → 0 ≤ τ → 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 →
      0 ≤ q → q ≤ 1 / 97 → (∀ k, |ω.1.2 k| ≤ √(N + 1 : ℕ)) →
      M * exp (-((N + 1 : ℕ) / 2)) ≤ 1 / 2 →
      (∀ σ ∈ A, ∀ k, τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ)) →
      2 ^ N * exp (-(ε * N)) ≤ A.card →
      ∫ w, (max (L * exp (-(N / L))) (∫ a, ∫ y, exp (u (S[N, t, v, q; w, a, y])) ∂γ₂
          ∂(smartPathBase N M).tilted (smartPathEnergy u t ω)))⁻¹ ^ 12 ∂Γ[N] ≤
        L * exp (L * τ ^ 2) := by
  obtain ⟨ε, L, hε, hL, H⟩ := exists_forall_integral_max_average_rpow_neg_le
  refine ⟨ε, L, hε, hL, fun N M u t τ v q ω A hN hu hu0 huτ hτ ht0 ht1 hv0 hv1 hq0 hq hg hM hA
    hAc => ?_⟩
  set b := L * exp (-(N / L)) with hb
  have hb0 : 0 ≤ b := (mul_pos hL (exp_pos _)).le
  refine le_of_eq_of_le ?_ (H N M u t τ v q ω A hN hu hu0 huτ hτ ht0 ht1 hv0 hv1 hq0 hq hg hM hA
    hAc)
  have h1 := measurePreserving_sumPiEquivProdPi fun _ : (Fin N ⊕ Unit) ⊕ Unit => gaussianReal 0 1
  have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin N ⊕ Unit => gaussianReal 0 1)).prod
    (measurePreserving_funUnique (gaussianReal 0 1) Unit)
  have h := h2.comp h1
  rw [← h.integral_comp (MeasurableEquiv.measurableEmbedding
    ((MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin N ⊕ Unit) ⊕ Unit => ℝ).trans
      ((MeasurableEquiv.refl (Fin N ⊕ Unit → ℝ)).prodCongr (MeasurableEquiv.funUnique Unit ℝ))))]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have hI : ∫ a, ∫ y, exp (u (S[N, t, v, q; w, a, y])) ∂γ₂
        ∂(smartPathBase N M).tilted (smartPathEnergy u t ω) =
      ∫ a, ∫ y : ℝ × ℝ, exp (u (√v * (cavityCoef N t a.1 ⬝ᵥ (fun i => w (.inl i)) +
          √((1 - t) / (N + 1)) * y.1) + √(1 - v) * (√q * w (.inr ()) + √(1 - q) * y.2)))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)
        ∂(smartPathBase N M).tilted (smartPathEnergy u t ω) :=
    integral_congr_ae (ae_of_all _ fun a =>
      (measurePreserving_piFinTwo fun _ : Fin 2 => gaussianReal 0 1).integral_comp
        (MeasurableEquiv.measurableEmbedding _) fun y : ℝ × ℝ =>
        exp (u (√v * (cavityCoef N t a.1 ⬝ᵥ (fun i => w (.inl i)) +
          √((1 - t) / (N + 1)) * y.1) + √(1 - v) * (√q * w (.inr ()) + √(1 - q) * y.2))))
  dsimp only
  rw [hI, rpow_neg (le_max_of_le_left hb0), inv_pow, ← rpow_natCast]
  rfl

/-- The denominator depends measurably on the shared variables. -/
private theorem measurable_field_average {u : ℝ → ℝ} (hu : Measurable u) (t v q : ℝ)
    (ρ : Measure (SmartPathState N M)) [SFinite ρ] :
    Measurable fun w : (Fin N ⊕ Unit) ⊕ Unit → ℝ =>
      ∫ a, ∫ y, exp (u (S[N, t, v, q; w, a, y])) ∂γ₂ ∂ρ := by
  have h : StronglyMeasurable fun p : (((Fin N ⊕ Unit) ⊕ Unit → ℝ) × SmartPathState N M) ×
      (Fin 2 → ℝ) => exp (u (S[N, t, v, q; p.1.1, p.1.2, p.2])) :=
    (hu.comp (measurable_cavity_field t v q)).exp.stronglyMeasurable
  exact (h.integral_prod_right' (ν := γ₂)).integral_prod_right'.measurable

/-- The numerator depends measurably on the shared variables. -/
private theorem stronglyMeasurable_replica_average {κ : Type*} [Fintype κ] {u : ℝ → ℝ}
    (hu : Measurable u) (c : κ → ℕ) (t v q : ℝ)
    (ρ : Measure (SmartPathState N M)) [SigmaFinite ρ]
    {f : (κ → SmartPathState N M) → ℝ} (hf : Measurable f) :
    StronglyMeasurable fun w : (Fin N ⊕ Unit) ⊕ Unit → ℝ =>
      ∫ a, f a * ∫ y, ∏ r, iteratedDeriv (c r) (fun x => exp (u x)) (S[N, t, v, q; w, a r, y r])
        ∂(Measure.pi fun _ : κ => γ₂) ∂(Measure.pi fun _ : κ => ρ) := by
  have hd (r) : Measurable (iteratedDeriv (c r) (fun x => exp (u x))) := by
    cases h : c r with
    | zero => simpa using hu.exp
    | succ n => rw [iteratedDeriv_succ]; exact measurable_deriv _
  have h : StronglyMeasurable fun p : (((Fin N ⊕ Unit) ⊕ Unit → ℝ) ×
      (κ → SmartPathState N M)) × (κ → Fin 2 → ℝ) =>
      ∏ r, iteratedDeriv (c r) (fun x => exp (u x)) (S[N, t, v, q; p.1.1, p.1.2 r, p.2 r]) :=
    (measurable_prod _ fun r _ => (hd r).comp ((measurable_cavity_field t v q).comp
      (f := fun p : (((Fin N ⊕ Unit) ⊕ Unit → ℝ) × (κ → SmartPathState N M)) ×
        (κ → Fin 2 → ℝ) => ((p.1.1, p.1.2 r), p.2 r)) (by fun_prop))).stronglyMeasurable
  exact ((hf.comp measurable_snd).stronglyMeasurable.mul
    (h.integral_prod_right' (ν := Measure.pi fun _ : κ => γ₂))).integral_prod_right'

/-- The Cauchy–Schwarz inequality between the numerator and the denominator, Eq. (9.83). -/
private theorem integral_abs_replica_ratio_le {u : ℝ → ℝ} (hu : Measurable u)
    (hu0 : ∀ y, u y ≤ 0) {D : ℝ} (hD : 1 ≤ D)
    (hd : ∀ j ≤ 3, ∀ x, |iteratedDeriv j (fun y => exp (u y)) x| ≤ D ^ j * exp (u x))
    {c : Fin 6 → ℕ} (hc : ∀ r, c r ≤ 3) (hc4 : ∑ r, c r ≤ 4)
    (ρ : Measure (SmartPathState N M)) [IsProbabilityMeasure ρ]
    {f : (Fin 6 → SmartPathState N M) → ℝ} (hf : Measurable f) {F : ℝ} (hF : ∀ a, |f a| ≤ F)
    {b K S : ℝ} (hb : 0 < b)
    (hK : ∫ w, (max b (∫ a, ∫ y, exp (u (S[N, t, v, q; w, a, y])) ∂γ₂ ∂ρ))⁻¹ ^ 12 ∂Γ[N] ≤ K)
    (hS : ∫ w, (∫ a, f a * ∫ y, ∏ r, iteratedDeriv (c r) (fun x => exp (u x))
        (S[N, t, v, q; w, a r, y r]) ∂(Measure.pi fun _ : Fin 6 => γ₂)
          ∂(Measure.pi fun _ : Fin 6 => ρ)) ^ 2 ∂Γ[N] ≤ S) :
    ∫ w, |(∫ a, f a * ∫ y, ∏ r, iteratedDeriv (c r) (fun x => exp (u x))
          (S[N, t, v, q; w, a r, y r]) ∂(Measure.pi fun _ : Fin 6 => γ₂)
        ∂(Measure.pi fun _ : Fin 6 => ρ)) /
        (∫ a, ∫ y, exp (u (S[N, t, v, q; w, a, y])) ∂γ₂ ∂ρ) ^ 6| ∂Γ[N] ≤
      √(K * S) + F * D ^ 4 * (K * b ^ 12) := by
  set Z : ((Fin N ⊕ Unit) ⊕ Unit → ℝ) → ℝ := fun w =>
    ∫ a, ∫ y, exp (u (S[N, t, v, q; w, a, y])) ∂γ₂ ∂ρ with hZ
  set X : ((Fin N ⊕ Unit) ⊕ Unit → ℝ) → ℝ := fun w =>
    ∫ a, f a * ∫ y, ∏ r, iteratedDeriv (c r) (fun x => exp (u x))
      (S[N, t, v, q; w, a r, y r]) ∂(Measure.pi fun _ : Fin 6 => γ₂)
        ∂(Measure.pi fun _ : Fin 6 => ρ) with hX
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF fun _ => (1, 0))
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hZpos (w) : 0 < Z w := by
    have h := integrable_exp_field (t := t) (v := v) (q := q) hu hu0 ρ w
    simp only [hZ]
    rw [← integral_prod _ h]
    exact integral_exp_pos h
  have hXZ (w) : |X w| ≤ F * D ^ 4 * Z w ^ 6 := by
    have h := abs_integral_replica_prod_le_pow (t := t) (v := v) (q := q) hu hu0 hD hd hc hc4 ρ hF
      w
    rwa [Fintype.card_fin] at h
  have hZm : Measurable Z := measurable_field_average hu t v q ρ
  have hXm : AEStronglyMeasurable X Γ[N] :=
    (stronglyMeasurable_replica_average hu c t v q ρ hf).aestronglyMeasurable
  have hZ1 (w) : Z w ≤ 1 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => (exp_pos _).le)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun a => ?_)).trans_eq (by simp)
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun y => ?_)).trans_eq (by simp)
    exact exp_le_one_iff.2 (hu0 _)
  have hX2 : MemLp X 2 Γ[N] := .of_bound hXm (F * D ^ 4) (ae_of_all _ fun w =>
    (hXZ w).trans (mul_le_of_le_one_right (mul_nonneg hF0 (pow_nonneg hD0 _))
      (pow_le_one₀ (hZpos w).le (hZ1 w))))
  have hK0 : 0 ≤ K := (integral_nonneg fun _ => pow_nonneg (inv_nonneg.2
    (le_max_of_le_left hb.le)) _).trans hK
  refine (integral_abs_div_pow_le_sqrt_add (k := 6) hZm hX2 hZpos hb
    (mul_nonneg hF0 (pow_nonneg hD0 _)) hXZ hK).trans ?_
  exact add_le_add_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS hK0)) _

/-- The constants of the bound for the ratio. -/
private theorem sqrt_add_le_mul_exp {L₁ L₂ L C I F D n : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h1 : L₁ ≤ L) (h2 : 2 * L₂ ≤ L) (h3 : √(L₁ * C) + √(L₁ * L₂) + L₁ ^ 13 ≤ L) (hC : 0 ≤ C)
    (hI : 0 ≤ I) (hF : 0 ≤ F) (hD : 1 ≤ D) (hn : 0 ≤ n) (τ : ℝ) :
    √(L₁ * exp (L₁ * τ ^ 2) * (C * I ^ 2 + F ^ 2 * D ^ 8 * (L₂ * exp (-(n / L₂))))) +
        F * D ^ 4 * (L₁ * exp (L₁ * τ ^ 2) * (L₁ * exp (-(n / L₁))) ^ 12) ≤
      L * exp (L * τ ^ 2) * (I + F * D ^ 4 * exp (-(n / L))) := by
  have hL : 0 < L := hL₁.trans_le h1
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  set e := exp (L₁ * τ ^ 2) with he
  set w := F * D ^ 4 * exp (-(n / L)) with hw
  have he1 : 1 ≤ e := one_le_exp (by positivity)
  have hw0 : 0 ≤ w := by positivity
  have hexp : exp (-(n / L₂)) ≤ exp (-(n / L)) ^ 2 := by
    rw [sq, ← exp_add, exp_le_exp, ← neg_add, neg_le_neg_iff, ← add_div,
      div_le_div_iff₀ hL hL₂]
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]
  have hsqrt : √(L₁ * e * (C * I ^ 2 + F ^ 2 * D ^ 8 * (L₂ * exp (-(n / L₂))))) ≤
      √(L₁ * C) * e * I + √(L₁ * L₂) * e * w := by
    rw [sqrt_le_left (by positivity)]
    have hx : L₁ * e * (C * I ^ 2) ≤ (√(L₁ * C) * e * I) ^ 2 := by
      rw [mul_pow, mul_pow, sq_sqrt (mul_nonneg hL₁.le hC)]
      have : e ≤ e ^ 2 := le_self_pow₀ he1 two_ne_zero
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg (mul_nonneg hL₁.le hC) (sq_nonneg I))]
    have hy : L₁ * e * (F ^ 2 * D ^ 8 * (L₂ * exp (-(n / L₂)))) ≤ (√(L₁ * L₂) * e * w) ^ 2 := by
      rw [mul_pow, mul_pow, sq_sqrt (mul_nonneg hL₁.le hL₂.le), hw]
      have : e ≤ e ^ 2 := le_self_pow₀ he1 two_ne_zero
      refine le_of_le_of_eq (mul_le_mul (mul_le_mul_of_nonneg_left this hL₁.le)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hL₂.le) (by positivity))
        (by positivity) (by positivity)) (by ring)
    rw [mul_add]
    refine (add_le_add hx hy).trans ?_
    nlinarith [mul_nonneg (show 0 ≤ √(L₁ * C) * e * I by positivity)
      (show 0 ≤ √(L₁ * L₂) * e * w by positivity)]
  have htail : F * D ^ 4 * (L₁ * e * (L₁ * exp (-(n / L₁))) ^ 12) ≤ L₁ ^ 13 * e * w := by
    have h12 : exp (-(n / L₁)) ^ 12 ≤ exp (-(n / L)) := by
      refine (pow_le_of_le_one (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
        (by norm_num)).trans (exp_le_exp.2 (neg_le_neg (by gcongr)))
    rw [mul_pow, hw]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h12 (by positivity)) (by positivity)) (by positivity)) (by ring)
  have heL : e ≤ exp (L * τ ^ 2) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  have hc1 : √(L₁ * C) ≤ L := by
    linarith [sqrt_nonneg (L₁ * L₂), pow_nonneg hL₁.le 13]
  have hc2 : √(L₁ * L₂) + L₁ ^ 13 ≤ L := by linarith [sqrt_nonneg (L₁ * C)]
  refine (add_le_add hsqrt htail).trans ?_
  calc √(L₁ * C) * e * I + √(L₁ * L₂) * e * w + L₁ ^ 13 * e * w
      = e * (√(L₁ * C) * I + (√(L₁ * L₂) + L₁ ^ 13) * w) := by ring
    _ ≤ exp (L * τ ^ 2) * (L * I + L * w) := mul_le_mul heL (add_le_add
        (mul_le_mul_of_nonneg_right hc1 hI) (mul_le_mul_of_nonneg_right hc2 hw0))
        (by positivity) (exp_pos _).le
    _ = L * exp (L * τ ^ 2) * (I + w) := by ring

/-- **The mean of the ratio of the cavity in `M`**, Eqs. (9.77)–(9.86). On a good disorder, the
mean over the shared variables of `X / Z ^ 6`, where `X` is an average over six replicas of `f`
times a derivative of total order at most four of `exp ∘ u`, is at most the average of `|f|` up to
an exponentially small term, although `Z` can be small and the derivatives of `u` huge. -/
theorem exists_forall_integral_abs_replica_prod_div_pow_le :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ (N M : ℕ) (u : ℝ → ℝ) (t τ v q : ℝ)
      (ω : SmartPathDisorder N M) (A : Finset (Fin N → ℤˣ)), N ≠ 0 → Measurable u →
      (∀ y, u y ≤ 0) → (∀ y, τ ≤ y → u y = 0) → 0 ≤ τ → 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 →
      0 ≤ q → q ≤ 1 / 97 → (∀ k, |ω.1.2 k| ≤ √(N + 1 : ℕ)) →
      M * exp (-((N + 1 : ℕ) / 2)) ≤ 1 / 2 →
      (∀ σ ∈ A, ∀ k, τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ)) →
      2 ^ N * exp (-(ε * N)) ≤ A.card →
      ContDiff ℝ 8 (fun y => exp (u y)) →
      (∀ j ≤ 8, ∃ C, ∀ x, |iteratedDeriv j (fun y => exp (u y)) x| ≤ C) → ∀ D : ℝ, 1 ≤ D →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j (fun y => exp (u y)) x| ≤ D ^ j * exp (u x)) →
      ∀ c : Fin 6 → ℕ, (∀ r, c r ≤ 3) → ∑ r, c r ≤ 4 →
      ∀ f : (Fin 6 → SmartPathState N M) → ℝ, Measurable f → ∀ F : ℝ, (∀ a, |f a| ≤ F) →
        let ρ := (smartPathBase N M).tilted (smartPathEnergy u t ω)
        ∫ w, |(∫ a, f a * ∫ y, ∏ r, iteratedDeriv (c r) (fun x => exp (u x))
              (S[N, t, v, q; w, a r, y r]) ∂(Measure.pi fun _ : Fin 6 => γ₂)
            ∂(Measure.pi fun _ : Fin 6 => ρ)) /
            (∫ a, ∫ y, exp (u (S[N, t, v, q; w, a, y])) ∂γ₂ ∂ρ) ^ 6| ∂Γ[N] ≤
          L * exp (L * τ ^ 2) *
            (∫ a, |f a| ∂(Measure.pi fun _ : Fin 6 => ρ) + F * D ^ 4 * exp (-(N / L))) := by
  obtain ⟨ε₁, L₁, hε₁, hL₁, H₁⟩ := exists_forall_integral_max_field_average_le
  obtain ⟨ε₂, C, L₂, hε₂, hC, hL₂, H₂⟩ := exists_forall_integral_sq_replica_prod_le
  set L : ℝ := max L₁ (max (2 * L₂) (√(L₁ * C) + √(L₁ * L₂) + L₁ ^ 13)) with hL
  have hLpos : 0 < L := lt_of_lt_of_le hL₁ (le_max_left _ _)
  refine ⟨min ε₁ ε₂, L, lt_min hε₁ hε₂, hLpos, ?_⟩
  intro N M u t τ v q ω A hN hu hu0 huτ hτ ht0 ht1 hv0 hv1 hq0 hq hg hM hA hAc hφ hb D hD hd c
    hc hc4 f hf F hF ρ
  have : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_tilted (integrable_exp_perceptron_smart_path_energy hu hu0 ω t)
  have hcard (ε : ℝ) (hε : min ε₁ ε₂ ≤ ε) : 2 ^ N * exp (-(ε * N)) ≤ A.card :=
    le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)))) (by positivity)) hAc
  have hsq := H₂ N M u t τ v q ω A hN hu hu0 huτ ht0 ht1 hv0 hv1 (hq.trans (by norm_num)) hg hM
    hA (hcard _ (min_le_right _ _)) hφ hb D hD hd c hc hc4 f hf F hF
  have hK := H₁ N M u t τ v q ω A hN hu hu0 huτ hτ ht0 ht1 hv0 hv1 hq0 hq hg hM hA
    (hcard _ (min_le_left _ _))
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF fun _ => (1, 0))
  refine (integral_abs_replica_ratio_le hu hu0 hD hd hc hc4 ρ hf hF (mul_pos hL₁ (exp_pos _))
    hK hsq).trans ?_
  exact sqrt_add_le_mul_exp (C := C) hL₁ hL₂ (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _)) hC.le
    (integral_nonneg fun _ => abs_nonneg _) hF0 hD (Nat.cast_nonneg N) τ

end SpinGlasses

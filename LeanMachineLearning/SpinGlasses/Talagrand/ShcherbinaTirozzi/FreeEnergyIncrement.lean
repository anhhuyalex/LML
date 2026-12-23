/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSuccAbove
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SplitDifference
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogSmoothing

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionConfined
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityTails
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation

/-!
# Adding a constraint to the Shcherbina--Tirozzi partition function

Confinement and the lower growth bound (3.6) give integrability of the quenched log partition
function, for any number of spins. The change after adding one constraint can then be written as
an average of the logarithm of a Gibbs expectation. The log-partition path has a Gaussian
endpoint and a fresh-row endpoint. Its replica averages can be written in the disorder
coordinates used for the auxiliary cavity bounds.

## Main declarations

* `SpinGlasses.integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian`
* `SpinGlasses.log_integral_exp_neg_shcherbinaTirozziHamiltonian_succ_sub`
* `SpinGlasses.integral_log_partition_shcherbinaTirozzi_sub_removeRow`
* `SpinGlasses.integral_log_integral_exp_neg_shcherbinaTirozziHamiltonian_succ_sub`
* `SpinGlasses.hasDerivAt_and_continuousOn_log_integral_exp_shcherbinaTirozziCavity`
* `SpinGlasses.integral_log_integral_exp_shcherbinaTirozziCavity_zero` and
  `SpinGlasses.integral_log_integral_exp_shcherbinaTirozziCavity_one`
* `SpinGlasses.integral_pi_shcherbinaTirozziCavity_eq_auxiliary`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- A function with derivative at most `D` is bounded below at the field of a point of the unit
ball. -/
private theorem neg_add_mul_sum_abs_le_of_norm_le_one {N : ℕ} {D L : ℝ} {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hD : ∀ x, |deriv u x| ≤ D) (hL : |u 0| ≤ L) (g : Fin (N + 1) → ℝ)
    {σ : ℝ^(N + 1)} (hσ : ‖σ‖ ≤ 1) :
    -(L + |D| * ∑ i, |g i|) ≤ u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g i * σ i) := by
  have h3 := norm_le_norm_zero_add_of_norm_deriv_le hu (fun x => (hD x).trans (le_abs_self D))
    ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g i * σ i)
  have h4 : |(Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g i * σ i| ≤ ∑ i, |g i| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀
      (Real.one_le_sqrt.2 (by simp)))).trans ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ?_))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (le_trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le σ i) hσ)
  refine le_trans (neg_le_neg ?_) (neg_le_of_abs_le h3)
  exact add_le_add hL (mul_le_mul_of_nonneg_left h4 (abs_nonneg D))

/-- The two confinement coefficients for the original model have polynomial moments.
This supplies the domination for the quenched log normalizer and the cavity path. -/
private theorem exists_shcherbinaTirozziHamiltonian_confinement_moments {N M : ℕ} (κ h : ℝ)
    {D : ℝ} {u : Fin M → ℝ → ℝ} (hu0 : ∀ k x, u k x ≤ 0) (hu : ∀ k, Differentiable ℝ (u k))
    (hD : ∀ k x, |deriv (u k) x| ≤ D) :
    ∃ B c : Dis[N + 1, M] → ℝ, Measurable B ∧ Measurable c ∧
      (∀ d, 0 ≤ B d) ∧ (∀ d, 0 ≤ c d) ∧
      (∀ k : ℕ, Integrable (fun d => (1 + B d + c d) ^ k) law[N + 1, M]) ∧
      (∀ d σ, -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ ≤
        B d * ‖σ‖ - κ * ‖σ‖ ^ 2) ∧
      ∀ d σ, ‖σ‖ ≤ 1 → -c d ≤ -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ := by
  let L : ℝ := ∑ j, |u j 0|
  let B (d : Dis[N + 1, M]) : ℝ := |h| * ∑ i, |d.2 i|
  let c (d : Dis[N + 1, M]) : ℝ := |κ| + B d + ∑ k, (|L| + |D| * ∑ i, |d.1 k i|)
  have hB_m : Measurable B := by fun_prop
  have hc_m : Measurable c := by fun_prop
  have hB (d : Dis[N + 1, M]) : 0 ≤ B d := by dsimp [B]; positivity
  have hc (d : Dis[N + 1, M]) : 0 ≤ c d := by dsimp [c, B]; positivity
  -- the quadratic term and the field are the case `u = 0` of the cavity bounds
  have hsplit (d : Dis[N + 1, M]) (σ : ℝ^(N + 1)) : -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ =
      -shcherbinaTirozziCavityHamiltonian κ h 0 0 1 0 0 d.1 d.2 σ +
        ∑ k, u k ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, d.1 k i * σ i) := by
    rw [shcherbinaTirozziCavityHamiltonian_one]
    simp only [shcherbinaTirozziHamiltonian, Pi.zero_apply, Finset.sum_const_zero]
    ring
  refine ⟨B, c, hB_m, hc_m, hB, hc, ?_, fun d σ => ?_, fun d σ hσ => ?_⟩
  · intro k
    have h0 := integrable_cavity_confinement_pow (N := N) (M := M) κ h 0 (rBar := 0) le_rfl
      (fun _ => L) (abs_nonneg D) k
    have hp : MeasurePreserving Prod.snd ((gaussianReal 0 0).prod law[N + 1, M]) law[N + 1, M] :=
      measurePreserving_snd
    have hm : Measurable fun d : Dis[N + 1, M] => (1 + B d + c d) ^ k :=
      ((measurable_const.add hB_m).add hc_m).pow_const k
    refine (hp.integrable_comp hm.aestronglyMeasurable).1
      (h0.mono' (hm.comp measurable_snd).aestronglyMeasurable ?_)
    have h00 : ∀ᵐ y ∂(gaussianReal 0 0), y = (0 : ℝ) := by
      rw [gaussianReal_zero_var]; exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    have hz := (Measure.quasiMeasurePreserving_fst (ν := law[N + 1, M])).ae h00
    filter_upwards [hz] with p hp0
    have hpos : 0 ≤ (1 + B p.2 + c p.2) ^ k := pow_nonneg (by linarith [hB p.2, hc p.2]) _
    rw [Function.comp_apply, Real.norm_of_nonneg hpos]
    simp [B, c, hp0]
  · have h1 := neg_shcherbinaTirozziCavityHamiltonian_le κ h 0 (r := 0) (rBar := 0) (t := 1)
      (u := 0) le_rfl zero_le_one le_rfl (fun _ => le_rfl) d.1 d.2 σ
    have h2 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) =>
      hu0 k ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, d.1 k i * σ i)
    rw [abs_zero, add_zero] at h1
    linarith only [hsplit d σ, h1, h2]
  · have h1 := le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h 0 (r := 0)
      (rBar := 0) (t := 1) (u := 0) (D := 0) le_rfl zero_le_one le_rfl (differentiable_const 0)
      (by simp) d.1 d.2 hσ
    have h6 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      neg_add_mul_sum_abs_le_of_norm_le_one (hu k) (hD k) ((Finset.single_le_sum
        (f := fun j => |u j 0|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)).trans
          (le_abs_self L)) (d.1 k) hσ
    rw [Finset.sum_neg_distrib] at h6
    simp only [abs_zero, add_zero, sub_self, zero_div, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero] at h1
    rw [hsplit]
    simp only [c, B]
    linarith only [h1, h6]

/-- Integrability of the quenched logarithm of the partition function in (3.131), for any
number of spins and constraints, under the lower growth bound (3.6). -/
theorem integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian {N M : ℕ} {κ h D : ℝ}
    (hκ : 0 < κ) {u : Fin M → ℝ → ℝ} (hum : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hgrow : ∀ k x, -D * (1 + |x|) ≤ u k x) :
    Integrable (fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) =>
      Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)))
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
  set γ := Measure.pi fun _ : Fin N => gaussianReal 0 1 with hγ
  set P := (Measure.pi fun _ : Fin M => γ).prod γ with hP
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hrow (c : ℝ) :
      Integrable (fun g : Fin N → ℝ => ‖WithLp.toLp 2 fun i => c * g i‖ ^ 2) γ := by
    simp only [EuclideanSpace.real_norm_sq_eq, mul_pow]
    exact integrable_finsetSum _ fun i _ =>
      ((measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i
        ).integrable_comp_of_integrable hsq).const_mul _
  let a (k : Fin M) (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) : ℝ^N :=
    WithLp.toLp 2 fun i => (Real.sqrt N)⁻¹ * d.1 k i
  let b (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) : ℝ^N := WithLp.toLp 2 fun i => h * d.2 i
  have ha (k) : Measurable (a k) := (WithLp.measurable_toLp 2 (Fin N → ℝ)).comp (by fun_prop)
  have hb : Measurable b := (WithLp.measurable_toLp 2 (Fin N → ℝ)).comp (by fun_prop)
  have hai (k) : Integrable (fun d => ‖a k d‖) P := by
    have hmp : MeasurePreserving (fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) => d.1 k) P γ :=
      (measurePreserving_eval (fun _ : Fin M => γ) k).comp measurePreserving_fst
    refine ((integrable_const (1 : ℝ)).add
      (hmp.integrable_comp_of_integrable (hrow (Real.sqrt N)⁻¹))).mono'
      (ha k).norm.aestronglyMeasurable (ae_of_all _ fun d => ?_)
    rw [norm_norm]
    change ‖a k d‖ ≤ 1 + ‖a k d‖ ^ 2
    nlinarith [sq_nonneg (‖a k d‖ - 1), norm_nonneg (a k d)]
  have hbi : Integrable (fun d => ‖b d‖ ^ 2) P := by
    have hmp : MeasurePreserving (Prod.snd : (Fin M → Fin N → ℝ) × (Fin N → ℝ) → _) P γ :=
      measurePreserving_snd
    exact hmp.integrable_comp_of_integrable (hrow h)
  refine (integrable_log_integral_exp_sum_comp_inner (volume : Measure (ℝ^N)) (P := P) hκ
    ha hb hai hbi hum hu0 hgrow).congr (ae_of_all _ fun d => ?_)
  refine congrArg Real.log (integral_congr_ae (ae_of_all _ fun σ => congrArg Real.exp ?_))
  simp only [a, b, EuclideanSpace.inner_toLp_const_mul_eq, shcherbinaTirozziHamiltonian]
  ring

/-- The constraint `k` contributes the term `u k (S k)` to the energy. -/
theorem neg_shcherbinaTirozziHamiltonian_eq_removeRow_add {N M : ℕ} (κ h : ℝ)
    (u : Fin (M + 1) → ℝ → ℝ) (k : Fin (M + 1)) (g : Fin (M + 1) → Fin N → ℝ) (g₀ : Fin N → ℝ)
    (σ : ℝ^N) :
    -shcherbinaTirozziHamiltonian κ h u g g₀ σ =
      -shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) (fun j => g (k.succAbove j))
        g₀ σ + u k ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) := by
  simp only [shcherbinaTirozziHamiltonian]
  rw [Fin.sum_univ_succAbove (fun j => u j ((Real.sqrt N)⁻¹ * ∑ i, g j i * σ i)) k]
  ring

/-- Adding one constraint changes the log partition function by the log of its old Gibbs
average, before averaging over the disorder. -/
theorem log_integral_exp_neg_shcherbinaTirozziHamiltonian_succ_sub {N M : ℕ} {κ h : ℝ}
    (hκ : 0 < κ) {u : Fin (M + 1) → ℝ → ℝ} (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (g : Fin (M + 1) → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    let e₀ : ℝ^N → ℝ := fun σ =>
      -shcherbinaTirozziHamiltonian κ h (fun j => u j.castSucc) (fun j => g j.castSucc) g₀ σ
    let A : ℝ^N → ℝ := fun σ => u (Fin.last M) ((Real.sqrt N)⁻¹ * ∑ i, g (Fin.last M) i * σ i)
    Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ)) -
        Real.log (∫ σ, Real.exp (e₀ σ)) =
      Real.log (∫ σ, Real.exp (A σ) ∂((volume : Measure (ℝ^N)).tilted e₀)) := by
  intro e₀ A
  have hsplit (σ : ℝ^N) : -shcherbinaTirozziHamiltonian κ h u g g₀ σ = e₀ σ + A σ := by
    simpa only [Fin.succAbove_last] using
      neg_shcherbinaTirozziHamiltonian_eq_removeRow_add κ h u (Fin.last M) g g₀ σ
  simp only [hsplit]
  refine log_integral_exp_add_sub_log_integral_exp
    (integrable_exp_neg_shcherbinaTirozziHamiltonian hκ (fun k => hu k.castSucc)
      (fun k => hu0 k.castSucc) _ _) ?_
  simp only [← hsplit]
  exact integrable_exp_neg_shcherbinaTirozziHamiltonian hκ hu hu0 _ _

/-- **The free energy increment.** Adding the constraint `k` changes the expected logarithm of the
partition function by the expected logarithm of a Gibbs average, with an independent row. -/
theorem integral_log_partition_shcherbinaTirozzi_sub_removeRow {N M : ℕ} {κ h D : ℝ}
    (hκ : 0 < κ) {u : Fin (M + 1) → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hD : ∀ k x, -D * (1 + |x|) ≤ u k x) (k : Fin (M + 1)) :
    Integrable (fun d : Dis[N, M] => ∫ g, Real.log (∫ x, Real.exp
        (u k ((Real.sqrt N)⁻¹ * ∑ i, g i * x i)) ∂gibbs[κ, h, fun j => u (k.succAbove j), d])
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)) law[N, M] ∧
    (∫ d : Dis[N, M + 1], Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ))
        ∂law[N, M + 1]) -
      ∫ d : Dis[N, M], Real.log (∫ σ, Real.exp
        (-shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) d.1 d.2 σ)) ∂law[N, M] =
      ∫ d : Dis[N, M], ∫ g, Real.log (∫ x, Real.exp (u k ((Real.sqrt N)⁻¹ * ∑ i, g i * x i))
        ∂gibbs[κ, h, fun j => u (k.succAbove j), d])
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ∂law[N, M] := by
  have he := measurePreserving_piSuccAbove_prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) k
  let f (p : Dis[N, M] × (Fin N → ℝ)) := Real.log (∫ x, Real.exp
    (u k ((Real.sqrt N)⁻¹ * ∑ i, p.2 i * x i)) ∂gibbs[κ, h, fun j => u (k.succAbove j), p.1])
  have hE : Measurable fun p : (Dis[N, M] × (Fin N → ℝ)) × ℝ^N =>
      -shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) p.1.1.1 p.1.1.2 p.2 :=
    Measurable.comp
      (g := fun q : Dis[N, M] × ℝ^N => -shcherbinaTirozziHamiltonian κ h
        (fun j => u (k.succAbove j)) q.1.1 q.1.2 q.2)
      (f := fun p : (Dis[N, M] × (Fin N → ℝ)) × ℝ^N => (p.1.1, p.2))
      (measurable_shcherbinaTirozziHamiltonian κ h fun j => hu (k.succAbove j)).neg
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hf : Measurable f := Real.measurable_log.comp (measurable_integral_tilted_dep hE
    ((hu k).comp (by fun_prop)).exp)
  let L (m : ℕ) (v : Fin m → ℝ → ℝ) (d : Dis[N, m]) : ℝ :=
    Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h v d.1 d.2 σ))
  have hL₁ : Integrable (L (M + 1) u) law[N, M + 1] :=
    integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian hκ hu hu0 hD
  have hL₀ : Integrable (L M fun j => u (k.succAbove j)) law[N, M] :=
    integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian hκ (fun j => hu _)
      (fun j => hu0 _) fun j => hD _
  have hinc (d : Dis[N, M + 1]) : f ((fun j => d.1 (k.succAbove j), d.2), d.1 k) =
      L (M + 1) u d - L M (fun j => u (k.succAbove j)) (fun j => d.1 (k.succAbove j), d.2) := by
    have h1 := integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ
      (fun j => hu (k.succAbove j)) (fun j => hu0 _) (fun j => d.1 (k.succAbove j)) d.2
    have h2 := integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ hu hu0 d.1 d.2
    simp only [neg_shcherbinaTirozziHamiltonian_eq_removeRow_add κ h u k d.1 d.2] at h2
    simp only [f, L, neg_shcherbinaTirozziHamiltonian_eq_removeRow_add κ h u k d.1 d.2]
    exact (log_integral_exp_add_sub_log_integral_exp h1 h2).symm
  have hmp : MeasurePreserving (fun d : Dis[N, M + 1] => ((fun j => d.1 (k.succAbove j)), d.2))
      law[N, M + 1] law[N, M] := measurePreserving_fst.comp he
  have hfi : Integrable f (law[N, M].prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)) :=
    (he.integrable_comp hf.aestronglyMeasurable).1 ((hL₁.sub
      (hmp.integrable_comp_of_integrable hL₀)).congr (ae_of_all _ fun d => (hinc d).symm))
  refine ⟨hfi.integral_prod_left, ?_⟩
  exact (integral_integral_eq_sub_of_measurePreserving_prod (f := f) (L := L (M + 1) u)
    (L₀ := L M fun j => u (k.succAbove j)) he hf.aestronglyMeasurable hL₁ hL₀ hinc).symm

/-- The unnormalized quenched free-energy increment after adding a single fresh Gaussian
constraint, for any number of spins. Divide the equality by the number of spins for (3.131). -/
theorem integral_log_integral_exp_neg_shcherbinaTirozziHamiltonian_succ_sub {N M : ℕ}
    {κ h D : ℝ} (hκ : 0 < κ) {u : Fin (M + 1) → ℝ → ℝ} (hum : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (hgrow : ∀ k x, -D * (1 + |x|) ≤ u k x) :
    let law (m : ℕ) : Measure ((Fin m → Fin N → ℝ) × (Fin N → ℝ)) :=
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)
    let L (m : ℕ) (v : Fin m → ℝ → ℝ) (d : (Fin m → Fin N → ℝ) × (Fin N → ℝ)) :=
      Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h v d.1 d.2 σ))
    let G (d : (Fin (M + 1) → Fin N → ℝ) × (Fin N → ℝ)) := (volume : Measure (ℝ^N)).tilted
      (fun σ => -shcherbinaTirozziHamiltonian κ h (fun j => u j.castSucc)
        (fun j => d.1 j.castSucc) d.2 σ)
    (∫ d, L (M + 1) u d ∂law (M + 1)) - (∫ d, L M (fun j => u j.castSucc) d ∂law M) =
      ∫ d, Real.log (∫ σ, Real.exp (u (Fin.last M) ((Real.sqrt N)⁻¹ *
        ∑ i, d.1 (Fin.last M) i * σ i))
        ∂(G d)) ∂law (M + 1) := by
  intro law L G
  let old : (Fin (M + 1) → Fin N → ℝ) × (Fin N → ℝ) → (Fin M → Fin N → ℝ) × (Fin N → ℝ) :=
    fun d => ((fun j => d.1 j.castSucc), d.2)
  have hmp : MeasurePreserving old (law (M + 1)) (law M) :=
    (measurePreserving_pi_comp_injective
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) (Fin.castSucc_injective M)).prod
      (MeasurePreserving.id _)
  have hi₁ : Integrable (L (M + 1) u) (law (M + 1)) :=
    integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian hκ hum hu0 hgrow
  have hi₀ : Integrable (L M fun j => u j.castSucc) (law M) :=
    integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian hκ (fun k => hum _)
      (fun k => hu0 _) (fun k => hgrow _)
  rw [← hmp.integral_comp_of_aestronglyMeasurable hi₀.aestronglyMeasurable]
  have hold : Integrable (fun d => L M (fun j => u j.castSucc) (old d)) (law (M + 1)) :=
    hmp.integrable_comp_of_integrable hi₀
  rw [← integral_sub hi₁ hold]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  exact log_integral_exp_neg_shcherbinaTirozziHamiltonian_succ_sub hκ hum hu0 d.1 d.2

/-- Along the fresh-constraint Gaussian path, the derivative of the quenched log normalizer
has the two overlap deviations as its coefficients. The centers may be any `0 ≤ q ≤ ρ`, and the
potential `u` of the fresh constraint need not be one of the potentials `U k` of the model. -/
theorem hasDerivAt_and_continuousOn_log_integral_exp_shcherbinaTirozziCavity
    {N M : ℕ} {κ h q ρ D₀ D D₂ : ℝ} (hκ : 0 < κ) (hq : 0 ≤ q) (hqρ : q ≤ ρ)
    {U : Fin M → ℝ → ℝ} (hU0 : ∀ k x, U k x ≤ 0) (hU : ∀ k, Differentiable ℝ (U k))
    (hUD : ∀ k x, |deriv (U k) x| ≤ D₀)
    {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let E₀ (d : Dis[N + 1, M]) (σ : ℝ^(N + 1)) :=
      -shcherbinaTirozziHamiltonian κ h U d.1 d.2 σ
    let S (v : ℝ) (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * p.1 i) +
        Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let P (d : Dis[N + 1, M]) :=
      ((volume : Measure (ℝ^(N + 1))).tilted (E₀ d)).prod (gaussianReal 0 1)
    let Φ (v : ℝ) := ∫ d, ∫ w, Real.log (∫ p, Real.exp (u (S v w p)) ∂(P d)) ∂γ ∂law[N + 1, M]
    let G (v : ℝ) (d : Dis[N + 1, M]) (w : Fin (N + 1) ⊕ Unit → ℝ) :=
      ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
        fun p => E₀ d p.1 + u (S v w p)
    ContinuousOn Φ (Icc 0 1) ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ ((1 / 2) *
        ((∫ d, ∫ w, ∫ p, (((N : ℝ) + 1)⁻¹ * ‖p.1‖ ^ 2 - ρ) *
          (deriv (deriv u) (S v w p) + deriv u (S v w p) ^ 2)
          ∂(G v d w) ∂γ ∂law[N + 1, M]) -
        (∫ d, ∫ w, ∫ σ : Fin 2 → ℝ^(N + 1) × ℝ,
          (((N : ℝ) + 1)⁻¹ * (∑ i, (σ 0).1 i * (σ 1).1 i) - q) *
          deriv u (S v w (σ 0)) * deriv u (S v w (σ 1))
          ∂(Measure.pi fun _ : Fin 2 => G v d w) ∂γ ∂law[N + 1, M]))) v := by
  intro γ E₀ S P Φ G
  obtain ⟨B, c, -, -, hB, -, hmom, hconf, hlow⟩ :=
    exists_shcherbinaTirozziHamiltonian_confinement_moments (N := N) (M := M) κ h hU0 hU hUD
  obtain ⟨X, Y, hX, hY, horth, hYY, hXX, hXm, hXb⟩ :=
    exists_auxCavity_field_coefficients_one N q
  have hem : Measurable (fun p : Dis[N + 1, M] × ℝ^(N + 1) => E₀ p.1 p.2) :=
    (measurable_shcherbinaTirozziHamiltonian κ h fun k => (hU k).continuous.measurable).neg
  have hS (v : ℝ) (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + Real.sqrt (ρ - q) * p.2)
        = S v w p := by
    rw [hX, hY]
  have hYY' : Y ⬝ᵥ Y = q := hYY.trans (Real.mul_self_sqrt hq)
  have hdiag (x : ℝ^(N + 1)) :
      X x ⬝ᵥ X x - (Y ⬝ᵥ Y + Real.sqrt (ρ - q) ^ 2) =
        ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ := by
    rw [hXX, hYY', Real.sq_sqrt (sub_nonneg.2 hqρ), EuclideanSpace.real_norm_sq_eq]
    simp only [pow_two, add_sub_cancel]
  have h := hasDerivAt_and_continuousOn_log_integral_exp_tilted_prod_gaussianReal_sqrt
    (volume : Measure (ℝ^(N + 1))) hκ hB hmom hem hconf hlow X Y hXm hXb horth
    (Real.sqrt (ρ - q)) hu hu₂ hu0 hD hD₂
  simp only [hS, hdiag] at h
  simpa only [hXX, hYY', Φ, P, G, γ] using h


/-- At the Gaussian endpoint the spin variable drops out of the inner integral. -/
theorem integral_log_integral_exp_shcherbinaTirozziCavity_zero {N M : ℕ} {κ h q ρ : ℝ}
    (hκ : 0 < κ) {U : Fin M → ℝ → ℝ} (hU : ∀ k, Measurable (U k)) (hU0 : ∀ k x, U k x ≤ 0)
    {u : ℝ → ℝ} (hu : Measurable u) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let G (d : Dis[N + 1, M]) := ((volume : Measure (ℝ^(N + 1))).tilted
      fun σ => -shcherbinaTirozziHamiltonian κ h U d.1 d.2 σ)
    (∫ d, ∫ w : Fin (N + 1) ⊕ Unit → ℝ, Real.log (∫ p : ℝ^(N + 1) × ℝ,
      Real.exp (u (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2))
      ∂((G d).prod (gaussianReal 0 1))) ∂γ ∂law[N + 1, M]) =
      ∫ z, Real.log (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ))
        ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) := by
  intro γ G
  let f : ℝ → ℝ := fun z =>
    Real.log (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1))
  have hm : Measurable f := by
    refine Real.measurable_log.comp ?_
    simpa only [one_mul] using measurable_integral_mul_exp_comp_add_gaussianReal hu
      (f := fun _ => (1 : ℝ)) measurable_const
      (by fun_prop : Measurable fun z : ℝ => Real.sqrt q * z) (Real.sqrt (ρ - q))
  have hpt (d : Dis[N + 1, M]) (w : Fin (N + 1) ⊕ Unit → ℝ) :
      Real.log (∫ p : ℝ^(N + 1) × ℝ,
        Real.exp (u (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2))
        ∂((G d).prod (gaussianReal 0 1))) = f (w (Sum.inr ())) := by
    have : IsProbabilityMeasure (G d) := isProbabilityMeasure_shcherbinaTirozziGibbs hκ hU hU0 _ _
    exact congrArg Real.log
      (integral_prod_fun_snd_of_isProbabilityMeasure (G d) (gaussianReal 0 1)
        (fun ξ => Real.exp (u (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * ξ))))
  simp_rw [hpt]
  change (∫ _ : Dis[N + 1, M], (∫ w, f (w (Sum.inr ())) ∂γ) ∂law[N + 1, M]) =
    ∫ z, f z ∂(gaussianReal 0 1)
  rw [integral_pi_eval (gaussianReal 0 1) (Sum.inr () : Fin (N + 1) ⊕ Unit)
    f hm.aestronglyMeasurable]
  simp

/-- A conditional log integral is unchanged when independent coordinates that do not enter
its integrand are removed. -/
private theorem integral_pi_comp_injective_log_integral_exp_prod_fst {I J A U : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace A] [MeasurableSpace U]
    (μ : Measure A) [SFinite μ] (ν : Measure U) [IsProbabilityMeasure ν] {i : I → J}
    (hi : Function.Injective i) {F : (I → U) → A → ℝ}
    (hF : Measurable fun q : (I → U) × A => F q.1 q.2) :
    (∫ w : J → U, Real.log (∫ p : A × U, Real.exp (F (w ∘ i) p.1) ∂(μ.prod ν))
      ∂(Measure.pi fun _ : J => ν)) =
      ∫ g : I → U, Real.log (∫ x, Real.exp (F g x) ∂μ) ∂(Measure.pi fun _ : I => ν) := by
  have hm : Measurable (fun g : I → U => Real.log (∫ x, Real.exp (F g x) ∂μ)) :=
    Real.measurable_log.comp hF.exp.stronglyMeasurable.integral_prod_right'.measurable
  calc
    _ = ∫ w : J → U, Real.log (∫ x, Real.exp (F (w ∘ i) x) ∂μ)
          ∂(Measure.pi fun _ : J => ν) := by
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      exact congrArg Real.log (integral_prod_fun_fst_of_isProbabilityMeasure μ ν
        (fun x => Real.exp (F (w ∘ i) x)))
    _ = _ := (measurePreserving_pi_comp_injective ν hi).integral_comp_of_aestronglyMeasurable
      hm.aestronglyMeasurable

/-- At the fresh-row endpoint the log average is the exact quenched increment. -/
theorem integral_log_integral_exp_shcherbinaTirozziCavity_one {N M : ℕ} {κ h D : ℝ}
    (hκ : 0 < κ) {u : Fin (M + 1) → ℝ → ℝ} (hum : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (hgrow : ∀ k x, -D * (1 + |x|) ≤ u k x) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let L (m : ℕ) (v : Fin m → ℝ → ℝ) (d : Dis[N + 1, m]) :=
      Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h v d.1 d.2 σ))
    let G (d : Dis[N + 1, M]) := ((volume : Measure (ℝ^(N + 1))).tilted
      fun σ => -shcherbinaTirozziHamiltonian κ h (fun j => u j.castSucc) d.1 d.2 σ)
    (∫ d, ∫ w : Fin (N + 1) ⊕ Unit → ℝ, Real.log (∫ p : ℝ^(N + 1) × ℝ,
      Real.exp (u (Fin.last M) ((Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * p.1 i))
      ∂((G d).prod (gaussianReal 0 1))) ∂γ ∂law[N + 1, M]) =
      (∫ d, L (M + 1) u d ∂law[N + 1, M + 1]) -
        (∫ d, L M (fun j => u j.castSucc) d ∂law[N + 1, M]) := by
  intro γ L G
  let μ := gaussianReal 0 1
  let γrow := Measure.pi fun _ : Fin (N + 1) => μ
  let f (d : Dis[N + 1, M]) (g : Fin (N + 1) → ℝ) :=
    Real.log (∫ σ, Real.exp (u (Fin.last M) ((Real.sqrt (N + 1))⁻¹ * ∑ i, g i * σ i)) ∂(G d))
  have hval (d : Dis[N + 1, M]) :
      (∫ w : Fin (N + 1) ⊕ Unit → ℝ, Real.log (∫ p : ℝ^(N + 1) × ℝ,
        Real.exp (u (Fin.last M) ((Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * p.1 i))
        ∂((G d).prod μ)) ∂γ) = ∫ g, f d g ∂γrow := by
    have : IsProbabilityMeasure (G d) :=
      isProbabilityMeasure_shcherbinaTirozziGibbs hκ (fun k => hum _) (fun k => hu0 _) _ _
    exact integral_pi_comp_injective_log_integral_exp_prod_fst (G d) μ
      (i := Sum.inl) Sum.inl_injective
      (F := fun g σ => u (Fin.last M) ((Real.sqrt (N + 1))⁻¹ * ∑ i, g i * σ i))
      ((hum _).comp (by fun_prop))
  calc
    _ = ∫ d, ∫ g, f d g ∂γrow ∂law[N + 1, M] := integral_congr_ae (ae_of_all _ hval)
    _ = _ := by
      simpa only [Fin.succAbove_last, Nat.cast_add_one] using
        (integral_log_partition_shcherbinaTirozzi_sub_removeRow (N := N + 1) (h := h) hκ hum hu0
          hgrow (Fin.last M)).2.symm

/-- Omit the extra scalar in the old disorder at the full-spin endpoint. -/
private theorem measurePreserving_auxDisorder_to_old_disorder {N M : ℕ} (r : ℝ≥0) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let P₀ : Measure Dis[N + 1, M] := law[N + 1, M]
    let P₁ : Measure Dis[N + 1, M + 1] := law[N + 1, M + 1]
    MeasurePreserving
      (fun p : (ℝ × Dis[N + 1, M + 1]) × ℝ =>
        (((fun j => p.1.2.1 j.castSucc), p.1.2.2),
          Sum.elim (p.1.2.1 (Fin.last M)) (fun _ : Unit => p.2)))
      (((gaussianReal 0 r).prod P₁).prod (gaussianReal 0 1)) (P₀.prod γ) := by
  intro γ P₀ P₁
  have hkeep : MeasurePreserving (Prod.snd : ℝ × Dis[N + 1, M] → Dis[N + 1, M])
      ((gaussianReal 0 r).prod P₀) P₀ := measurePreserving_snd
  exact (hkeep.prod (MeasurePreserving.id γ)).comp
    (measurePreserving_auxDisorder_to_shared (N := N) (M := M) r)

/-- At the full-spin endpoint, the joint replica average in the log path can be taken in the
disorder coordinates of the auxiliary cavity estimates. -/
theorem integral_pi_shcherbinaTirozziCavity_eq_auxiliary {N M : ℕ} {κ h D₀ D : ℝ}
    (hκ : 0 < κ) {v : ℝ} (hv : v ∈ Icc 0 1) (q ρ : ℝ)
    {U : Fin M → ℝ → ℝ} (hU : ∀ k, Differentiable ℝ (U k)) (hU0 : ∀ k x, U k x ≤ 0)
    (hUD : ∀ k x, |deriv (U k) x| ≤ D₀) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    (hD : ∀ x, |deriv u x| ≤ D) {R : Type*} [Fintype R]
    {F : (Fin (N + 1) ⊕ Unit → ℝ) → (R → ℝ^(N + 1) × ℝ) → ℝ}
    (hFm : Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) ×
      (R → ℝ^(N + 1) × ℝ) => F p.1 p.2)
    {C : ℝ} {m : ℕ} (hFb : ∀ w a, |F w a| ≤ C * ∏ i, (1 + ‖a i‖) ^ m) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let γ₁ := gaussianReal 0 1
    let S (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * p.1 i) +
        Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let G (d : Dis[N + 1, M]) (w : Fin (N + 1) ⊕ Unit → ℝ) :=
      ((volume : Measure (ℝ^(N + 1))).prod γ₁).tilted
        fun p => -shcherbinaTirozziHamiltonian κ h U d.1 d.2 p.1 + u (S w p)
    let old (d : Dis[N + 1, M + 1]) : Dis[N + 1, M] := ((fun j => d.1 j.castSucc), d.2)
    let fresh (d : Dis[N + 1, M + 1]) (z : ℝ) : Fin (N + 1) ⊕ Unit → ℝ :=
      Sum.elim (d.1 (Fin.last M)) (fun _ => z)
    (∫ d, ∫ w, ∫ a : R → ℝ^(N + 1) × ℝ, F w a
      ∂(Measure.pi fun _ : R => G d w) ∂γ ∂law[N + 1, M]) =
      ∫ p : (ℝ × Dis[N + 1, M + 1]) × ℝ, ∫ a : R → ℝ^(N + 1) × ℝ, F (fresh p.1.2 p.2) a
      ∂(Measure.pi fun _ : R => G (old p.1.2) (fresh p.1.2 p.2))
        ∂(((gaussianReal 0 0).prod law[N + 1, M + 1]).prod γ₁) := by
  intro γ γ₁ S G old fresh
  let f (p : Dis[N + 1, M] × (Fin (N + 1) ⊕ Unit → ℝ)) :=
    ∫ a : R → ℝ^(N + 1) × ℝ, F p.2 a ∂(Measure.pi fun _ : R => G p.1 p.2)
  obtain ⟨B, c, -, -, hB, -, hmom, hconf, hlow⟩ :=
    exists_shcherbinaTirozziHamiltonian_confinement_moments (N := N) (M := M) κ h hU0 hU hUD
  obtain ⟨X, Y, hX, hY, -, -, -, hXm, hXb⟩ := exists_auxCavity_field_coefficients_one N q
  have hE : Measurable fun p : Dis[N + 1, M] × ℝ^(N + 1) =>
      -shcherbinaTirozziHamiltonian κ h U p.1.1 p.1.2 p.2 :=
    (measurable_shcherbinaTirozziHamiltonian κ h fun k => (hU k).continuous.measurable).neg
  have hS (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + Real.sqrt (ρ - q) * p.2)
        = S w p := by
    rw [hX, hY]
  have hi : Integrable f ((law[N + 1, M]).prod γ) := by
    have h := integrable_prod_pi_tilted_prod_gaussianReal_sqrt
      (volume : Measure (ℝ^(N + 1))) law[N + 1, M] hκ hB hmom hE hconf hlow X Y hXm hXb
      (Real.sqrt (ρ - q)) hu hu0 hD hv.1 hv.2 hFm hFb
    simpa only [hS] using h
  have hmp := measurePreserving_auxDisorder_to_old_disorder (N := N) (M := M) 0
  exact (integral_prod _ hi).symm.trans
    (hmp.integral_comp_of_aestronglyMeasurable hi.aestronglyMeasurable).symm

end SpinGlasses

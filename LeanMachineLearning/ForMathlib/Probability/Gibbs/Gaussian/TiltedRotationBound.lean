/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.TiltedDerivBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TiltedSteinRatio
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv

/-!
# Disorder-averaged rotation derivative and Hölder bounds for replica Gibbs states

Model-free tools averaging the Gaussian rotation derivative-and-integration-by-parts identity
`hasDerivAt_integral_gaussian_tilted_rotation_ibp` over an arbitrary outer probability space
`(Ω₀, P₀)` of old disorders, and bounding the resulting replica pair averages by Hölder's
inequality (both for interior conjugate exponents `Real.HolderConjugate p q` and for the endpoints
`(1, ∞)` and `(∞, 1)`). The derivative is `sin s cos s` times a quantity bounded by the old Gibbs
averages of the product of the observable and the covariance difference
(`exists_hasDerivAt_integral_integral_gaussian_tilted_rotation_abs_le_of_pair_le`). For square
integrable observables it is quadratically small
(`exists_hasDerivAt_integral_integral_gaussian_tilted_rotation_abs_le`).

No uniform deterministic bound is imposed on the random old-system observable `f`: only
`L¹`-integrability under the old Gibbs law is needed for differentiation under the outer integral,
and only the indicated `L^p` (or a.e. essential-supremum) moment is needed for the Hölder step.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace ProbabilityTheory

/-- **The rotated field `cos s * X + sin s * Y` is measurable** in the old state and the auxiliary
Gaussian coordinates, when the old state enters only through a finite label `π`. -/
theorem measurable_rotation_field {α L K_sh K_aux : Type*} [MeasurableSpace α]
    [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype K_sh] [Fintype K_aux]
    {π : α → L} (hπ : Measurable π) (X_sh Y_sh : L → K_sh → ℝ) (X_aux Y_aux : L → K_aux → ℝ)
    (s : ℝ) (w : K_sh → ℝ) :
    Measurable fun q : α × (K_aux → ℝ) =>
      Real.cos s * (X_sh (π q.1) ⬝ᵥ w + X_aux (π q.1) ⬝ᵥ q.2) +
        Real.sin s * (Y_sh (π q.1) ⬝ᵥ w + Y_aux (π q.1) ⬝ᵥ q.2) := by
  have h (F_sh : L → K_sh → ℝ) (F_aux : L → K_aux → ℝ) :=
    (measurable_dotProduct_label_add_dotProduct_label hπ F_sh F_aux).comp
      (measurable_prodMk_left (x := w))
  exact ((h X_sh X_aux).const_mul _).add ((h Y_sh Y_aux).const_mul _)

/-- An old-state observable remains integrable after attaching independent coordinates,
adding fresh replicas and applying a bounded tilt. Its absolute first moment increases
by at most `exp (2 |ι| B)`. -/
theorem integrable_pi_tilted_prod_fst_abs_and_le
    {α β R ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype R] [Fintype ι]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (γ : Measure β) [IsProbabilityMeasure γ]
    {V : α × β → ℝ} (hVm : Measurable V) {B : ℝ} (hVb : ∀ q, |V q| ≤ B)
    {e : R → ι} (he : Function.Injective e)
    {f : (R → α) → ℝ} (hfi : Integrable f (Measure.pi fun _ : R => μ₀)) :
    Integrable (fun σ : ι → α × β => |f (fun r => (σ (e r)).1)|)
        (Measure.pi fun _ : ι => (μ₀.prod γ).tilted V) ∧
      (∫ σ : ι → α × β, |f (fun r => (σ (e r)).1)|
          ∂(Measure.pi fun _ : ι => (μ₀.prod γ).tilted V)) ≤
        Real.exp (2 * (Fintype.card ι : ℝ) * B) *
          ∫ a, |f a| ∂(Measure.pi fun _ : R => μ₀) := by
  have h := integrable_comp_and_integral_pi_tilted_comp_le (μ := μ₀.prod γ) hVm
    (fun q => le_of_abs_le (hVb q))
    (exp_le_exp_div_mul_integral_exp hVm.aemeasurable (ae_of_all _ hVb)) measurable_fst he (f := f)
    (by simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hfi)
  simpa only [Measure.map_fst_prod, measure_univ, one_smul, probReal_univ, div_one,
    ← Real.exp_natCast_mul, mul_comm (2 : ℝ), mul_assoc] using h

/-- **A quenched replica average of an observable dominated by an old-state observable.** If the
observable `J` is at most `M |f|`, where `f` depends only on the old states of the replicas `e r`,
then its average over a bounded tilt and over a further probability measure `ρ` is at most
`M exp (2 |ι| B) ∫ |f|`. -/
theorem abs_integral_integral_pi_tilted_prod_le_of_abs_le_mul_fst
    {W α β R ι : Type*} [MeasurableSpace W] [MeasurableSpace α] [MeasurableSpace β] [Fintype R]
    [Fintype ι] (ρ : Measure W) [IsProbabilityMeasure ρ]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (γ : Measure β) [IsProbabilityMeasure γ]
    {V : W → α × β → ℝ} (hVm : ∀ w, Measurable (V w)) {B : ℝ} (hVb : ∀ w q, |V w q| ≤ B)
    {e : R → ι} (he : Function.Injective e)
    {f : (R → α) → ℝ} (hfi : Integrable f (Measure.pi fun _ : R => μ₀))
    {J : W → (ι → α × β) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ w σ, |J w σ| ≤ M * |f fun r => (σ (e r)).1|) :
    |∫ w, ∫ σ, J w σ ∂(Measure.pi fun _ : ι => (μ₀.prod γ).tilted (V w)) ∂ρ| ≤
      M * Real.exp (2 * (Fintype.card ι : ℝ) * B) *
        ∫ a, |f a| ∂(Measure.pi fun _ : R => μ₀) := by
  have h := abs_integral_integral_pi_tilted_le_of_abs_le_mul_comp (P := ρ) (μ := μ₀.prod γ) hVm
    (fun w q => le_of_abs_le (hVb w q))
    (fun w => exp_le_exp_div_mul_integral_exp (hVm w).aemeasurable (ae_of_all _ (hVb w)))
    (integrable_const _) measurable_fst he (f := f)
    (by simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hfi) hM hJ
  simpa only [Measure.map_fst_prod, measure_univ, one_smul, probReal_univ, div_one, integral_const,
    smul_eq_mul, one_mul, ← Real.exp_natCast_mul, mul_comm (2 : ℝ), mul_assoc] using h

/-- Tilted replica integral of `f(σ ∘ e).1 * H σ` bounded by `M_H * exp(2 |ι| B)` times the
`L¹`-norm of `f` under the untilted product law `pi μ₀`. -/
theorem abs_integral_pi_tilted_prod_fst_mul_le
    {α β R ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype R] [Fintype ι]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (γ : Measure β) [IsProbabilityMeasure γ]
    {V : α × β → ℝ} (hVm : Measurable V) {B : ℝ} (hVb : ∀ q, |V q| ≤ B)
    {e : R → ι} (he : Function.Injective e)
    {f : (R → α) → ℝ} (hfi : Integrable f (Measure.pi fun _ : R => μ₀))
    (H : (ι → α × β) → ℝ) {M_H : ℝ} (hMH0 : 0 ≤ M_H) (hHb : ∀ σ, |H σ| ≤ M_H) :
    |∫ σ : ι → α × β, f (fun r => (σ (e r)).1) * H σ
      ∂(Measure.pi fun _ : ι => (μ₀.prod γ).tilted V)| ≤
    M_H * Real.exp (2 * (Fintype.card ι : ℝ) * B) *
      ∫ a, |f a| ∂(Measure.pi fun _ : R => μ₀) := by
  have h := abs_integral_integral_pi_tilted_prod_le_of_abs_le_mul_fst (Measure.dirac ()) μ₀ γ
    (fun _ => hVm) (fun _ => hVb) he hfi hMH0
    (J := fun _ σ => f (fun r => (σ (e r)).1) * H σ) fun _ σ => by
      rw [mul_comm M_H]
      exact abs_mul_le_mul_of_abs_le le_rfl (hHb σ)
  simpa only [integral_dirac] using h

/-- The standard Gaussian law of a vector with the index set `K`. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

section RandomOldSystem

variable {Ω₀ α L K_sh K_aux R : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α]
  [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
  [Fintype K_sh] [Fintype K_aux] [Fintype R] [DecidableEq R]
  (P₀ : Measure Ω₀) (μ₀ : Ω₀ → Measure α) [∀ ω₀, IsProbabilityMeasure (μ₀ ω₀)]
  (π : α → L) (hπ : Measurable π) (X_sh Y_sh : L → K_sh → ℝ) (X_aux Y_aux : L → K_aux → ℝ)
  (horth_sh : ∀ m m', X_sh m ⬝ᵥ Y_sh m' = 0) (horth_aux : ∀ m m', X_aux m ⬝ᵥ Y_aux m' = 0)
  (hvar : ∀ m, X_sh m ⬝ᵥ X_sh m + X_aux m ⬝ᵥ X_aux m =
    Y_sh m ⬝ᵥ Y_sh m + Y_aux m ⬝ᵥ Y_aux m)
  {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
  {B D₁ D₂ : ℝ} (hB : ∀ x, |u x| ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
  (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
  (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
  (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
  {M₀ M₁ M₂ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r)
  (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂ r) {f : Ω₀ → (R → α) → ℝ}

/-- The rotated field at the angle `s`, for the shared Gaussian vector `w` and the state `q`. -/
local notation "S[" s ", " w ", " q "]" =>
  Real.cos s * (X_sh (π (Prod.fst q)) ⬝ᵥ w + X_aux (π (Prod.fst q)) ⬝ᵥ Prod.snd q) +
    Real.sin s * (Y_sh (π (Prod.fst q)) ⬝ᵥ w + Y_aux (π (Prod.fst q)) ⬝ᵥ Prod.snd q)

/-- The difference of the shared covariances of `Y` and `X`. -/
local notation "C[" m ", " m' "]" => Y_sh m ⬝ᵥ Y_sh m' - X_sh m ⬝ᵥ X_sh m'

/-- The Gibbs law of one replica for the old disorder `ω₀`, at the angle `s`. -/
local notation "ν[" ω₀ ", " s ", " w "]" =>
  Measure.tilted (Measure.prod (μ₀ ω₀) γ[K_aux]) fun q : α × (K_aux → ℝ) => u (S[s, w, q])

/-- The derivative of `ψ r * exp u` relative to `exp u`. -/
local notation "ψ₁[" r ", " x "]" => deriv (ψ r) x + ψ r x * deriv u x

/-- The quenched average of `f ω₀ ∏ r, ψ r (S r)` for the old disorder `ω₀`. -/
local notation "avg[" ω₀ ", " s "]" =>
  ∫ w, ∫ σ : R → α × (K_aux → ℝ), f ω₀ (fun r => Prod.fst (σ r)) * ∏ r, ψ r (S[s, w, σ r])
    ∂(Measure.pi fun _ : R => ν[ω₀, s, w]) ∂γ[K_sh]

/-- The four groups of terms in `hasDerivAt_integral_gaussian_tilted_rotation_ibp`. -/
local notation "covGroups[" ω₀ ", " s "]" =>
  (∑ i : R, ∑ j ∈ Finset.erase Finset.univ i, ∫ w, ∫ σ : R → α × (K_aux → ℝ),
      f ω₀ (fun r => Prod.fst (σ r)) * C[π (Prod.fst (σ i)), π (Prod.fst (σ j))] *
        (ψ₁[i, S[s, w, σ i]] * ψ₁[j, S[s, w, σ j]] *
          ∏ r ∈ Finset.erase (Finset.erase Finset.univ i) j, ψ r (S[s, w, σ r]))
      ∂(Measure.pi fun _ : R => ν[ω₀, s, w]) ∂γ[K_sh]) -
  (Fintype.card R : ℝ) * ∑ i : R, ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
      f ω₀ (fun r => Prod.fst (σ (some r))) *
        C[π (Prod.fst (σ (some i))), π (Prod.fst (σ none))] *
        (ψ₁[i, S[s, w, σ (some i)]] *
          ∏ r ∈ Finset.erase Finset.univ i, ψ r (S[s, w, σ (some r)])) *
        deriv u (S[s, w, σ none])
      ∂(Measure.pi fun _ : Option R => ν[ω₀, s, w]) ∂γ[K_sh] -
  (Fintype.card R : ℝ) * ∑ j : R, ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
      f ω₀ (fun r => Prod.fst (σ (some r))) *
        C[π (Prod.fst (σ none)), π (Prod.fst (σ (some j)))] *
        (ψ₁[j, S[s, w, σ (some j)]] *
          ∏ r ∈ Finset.erase Finset.univ j, ψ r (S[s, w, σ (some r)])) *
        deriv u (S[s, w, σ none])
      ∂(Measure.pi fun _ : Option R => ν[ω₀, s, w]) ∂γ[K_sh] +
  (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
    ∫ w, ∫ σ : Option (Option R) → α × (K_aux → ℝ),
      f ω₀ (fun r => Prod.fst (σ (some (some r)))) *
        C[π (Prod.fst (σ (some none))), π (Prod.fst (σ none))] *
        (∏ r : R, ψ r (S[s, w, σ (some (some r))])) *
        deriv u (S[s, w, σ (some none)]) * deriv u (S[s, w, σ none])
      ∂(Measure.pi fun _ : Option (Option R) => ν[ω₀, s, w]) ∂γ[K_sh]

omit [MeasurableSpace Ω₀] in
include hπ hu hB hM₀ hM₁ hD₁ in
/-- The quenched average and the four groups of covariance terms are bounded by the first moment of
the old observable, uniformly in the angle. -/
private theorem exists_forall_abs_rotation_average_le :
    ∃ K, ∀ ω₀, Integrable (f ω₀) (Measure.pi fun _ : R => μ₀ ω₀) → ∀ s,
      |avg[ω₀, s]| ≤ K * ∫ a, |f ω₀ a| ∂(Measure.pi fun _ : R => μ₀ ω₀) ∧
      |covGroups[ω₀, s]| ≤ K * ∫ a, |f ω₀ a| ∂(Measure.pi fun _ : R => μ₀ ω₀) := by
  obtain ⟨M_cov, hM_cov, hcov⟩ : ∃ M, 0 ≤ M ∧ ∀ m m', |C[m, m']| ≤ M := by
    obtain ⟨M, hM⟩ := exists_abs_le_of_finite fun p : L × L => C[Prod.fst p, Prod.snd p]
    exact ⟨|M|, abs_nonneg M, fun m m' => (hM (m, m')).trans (le_abs_self M)⟩
  have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  obtain ⟨hP, hprod, hprod_i, hprod_ij⟩ := abs_prod_tiltedDeriv_le hM₀ hM₁ hD₁
  set P := ∏ r, (M₀ r + (M₁ r + M₀ r * D₁))
  set M := M_cov * P
  have hM : 0 ≤ M := mul_nonneg hM_cov hP
  have hbase {F c m m' p} (hc : |p| ≤ P) (hC : c = C[m, m']) : |F * c * p| ≤ M * |F| :=
    (abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le le_rfl (hC ▸ hcov m m')) hc).trans_eq
      (by ring)
  have hstep {x y N F : ℝ} (hx : |x| ≤ N * F) (hy : |y| ≤ D₁) : |x * y| ≤ N * D₁ * F :=
    (abs_mul_le_mul_of_abs_le hx hy).trans_eq (by ring)
  have hbound {ω₀} (hfi : Integrable (f ω₀) (Measure.pi fun _ : R => μ₀ ω₀)) s :=
    fun {ι : Type _} [Fintype ι] {e : R → ι} (he : Function.Injective e) {M : ℝ} (hM : 0 ≤ M)
        {J : (K_sh → ℝ) → (ι → α × (K_aux → ℝ)) → ℝ} =>
      abs_integral_integral_pi_tilted_prod_le_of_abs_le_mul_fst (J := J) γ[K_sh] (μ₀ ω₀) γ[K_aux]
        (V := fun w q => u (S[s, w, q])) (fun w => hu.continuous.measurable.comp
          (measurable_rotation_field hπ X_sh Y_sh X_aux Y_aux s w)) (fun w q => hB _) he hfi hM
  let n : ℝ := Fintype.card R
  let K₂ := n ^ 2 * (M * Real.exp (2 * n * B)) +
    n ^ 2 * (M * D₁ * Real.exp (2 * (Fintype.card (Option R) : ℝ) * B)) +
    n ^ 2 * (M * D₁ * Real.exp (2 * (Fintype.card (Option R) : ℝ) * B)) + n * (n + 1) *
      (M * D₁ * D₁ * Real.exp (2 * (Fintype.card (Option (Option R)) : ℝ) * B))
  refine ⟨max (P * Real.exp (2 * n * B)) K₂, fun ω₀ hfi s => ⟨(hbound hfi s Function.injective_id
    hP fun w σ => (abs_mul_le_mul_of_abs_le le_rfl (hprod fun r => S[s, w, σ r])).trans_eq
      (mul_comm _ _)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩⟩
  refine (Finset.abs_replica_groups_le _ _ _ _ (by positivity)
    (fun i j hij => hbound hfi s Function.injective_id hM fun w σ =>
      hbase (hprod_ij i j hij fun r => S[s, w, σ r]) rfl)
    (fun i => hbound hfi s (Option.some_injective R) (mul_nonneg hM hD0) fun w σ =>
      hstep (hbase (hprod_i i fun r => S[s, w, σ (some r)]) rfl) (hD₁ _))
    (fun j => hbound hfi s (Option.some_injective R) (mul_nonneg hM hD0) fun w σ =>
      hstep (hbase (hprod_i j fun r => S[s, w, σ (some r)]) rfl) (hD₁ _))
    (hbound hfi s ((Option.some_injective _).comp (Option.some_injective R))
      (mul_nonneg (mul_nonneg hM hD0) hD0) fun w σ =>
      hstep (hstep (hbase (hprod fun r => S[s, w, σ (some (some r))]) rfl) (hD₁ _))
        (hD₁ _))).trans_eq ?_
  ring

include hπ horth_sh horth_aux hvar hu hu₂ hB hD₁ hD₂ hψd hψ₂d hM₀ hM₁ hM₂ in
/-- **Disorder-averaged Gaussian rotation derivative and integration by parts.** Averaging
`hasDerivAt_integral_gaussian_tilted_rotation_ibp` over an outer measure `P₀` uses integrability of
almost every section `f ω₀` under `pi(μ₀ ω₀)`, integrability of its first absolute moment under
`P₀`, and almost-everywhere measurability of the quenched expectation at every angle. -/
theorem hasDerivAt_integral_integral_gaussian_tilted_rotation_ibp
    (hf_mem : ∀ᵐ ω₀ ∂P₀, Integrable (f ω₀) (Measure.pi fun _ : R => μ₀ ω₀))
    (hf_int : Integrable (fun ω₀ => ∫ a, |f ω₀ a| ∂(Measure.pi fun _ : R => μ₀ ω₀)) P₀)
    (hGm : ∀ s, AEStronglyMeasurable (fun ω₀ => avg[ω₀, s]) P₀) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ ω₀, avg[ω₀, s] ∂P₀)
      (Real.sin s₀ * Real.cos s₀ * ∫ ω₀, covGroups[ω₀, s₀] ∂P₀) s₀ := by
  obtain ⟨K, hK⟩ := exists_forall_abs_rotation_average_le μ₀ π hπ X_sh Y_sh X_aux Y_aux hu hB hD₁ ψ
    hM₀ hM₁ (f := f)
  have hG_deriv : ∀ᵐ ω₀ ∂P₀, ∀ s, HasDerivAt (fun s' => avg[ω₀, s'])
      (Real.sin s * Real.cos s * (covGroups[ω₀, s])) s := hf_mem.mono fun ω₀ hfi s =>
    hasDerivAt_integral_gaussian_tilted_rotation_ibp (μ₀ ω₀) π hπ X_sh Y_sh X_aux Y_aux
      horth_sh horth_aux hvar hu hu₂ hB hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hfi s
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P₀) Filter.univ_mem
    (Filter.Eventually.of_forall hGm) ((hf_int.const_mul K).mono' (hGm s₀)
      (hf_mem.mono fun ω₀ hfi => (hK ω₀ hfi s₀).1))
    (aestronglyMeasurable_of_hasDerivAt_param (hG_deriv.mono fun _ hω => hω s₀) hGm)
    (hf_mem.mono fun ω₀ hfi s _ => (abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le
      (Real.abs_sin_le_one s) (Real.abs_cos_le_one s)) (hK ω₀ hfi s).2))
    ((hf_int.const_mul K).const_mul (1 * 1))
    (hG_deriv.mono fun _ hω s _ => hω s)).2.congr_deriv (integral_const_mul _ _)

omit [MeasurableSpace Ω₀] [DecidableEq R] in
include hπ hu hB in
/-- One group of covariance terms: the bounded tilt costs the factor `exp (2 |ι| B)`, after which
only the old Gibbs average of `|f C|` is left. The replicas `ι` embed into those of
`Option (Option R)`, compatibly with the replicas of `f`. -/
private theorem abs_integral_integral_rotation_pair_le {ω₀ : Ω₀}
    (hf : Integrable (f ω₀) (Measure.pi fun _ : R => μ₀ ω₀)) {Q : ℝ}
    (hQ : ∀ i j : Option (Option R), i ≠ j → ∫ a : Option (Option R) → α,
      |f ω₀ (fun r => a (some (some r))) * C[π (a i), π (a j)]|
        ∂(Measure.pi fun _ : Option (Option R) => μ₀ ω₀) ≤ Q) (s : ℝ)
    {ι : Type*} [Fintype ι] {e : R → ι} {ρ : ι → Option (Option R)} (hρ : Function.Injective ρ)
    (he : ∀ r, ρ (e r) = some (some r)) {i j : ι} (hij : i ≠ j)
    {M : ℝ} (hM : 0 ≤ M) {J : (K_sh → ℝ) → (ι → α × (K_aux → ℝ)) → ℝ}
    (hJ : ∀ w σ, |J w σ| ≤ M * |f ω₀ (fun r => (σ (e r)).1) * C[π (σ i).1, π (σ j).1]|) :
    |∫ w, ∫ σ, J w σ ∂(Measure.pi fun _ : ι => ν[ω₀, s, w]) ∂γ[K_sh]| ≤
      M * Real.exp (2 * (Fintype.card ι : ℝ) * B) * Q := by
  obtain ⟨K, hK⟩ := exists_abs_le_of_finite fun p : L × L => C[Prod.fst p, Prod.snd p]
  have hCm : Measurable fun p : L × L => C[Prod.fst p, Prod.snd p] := measurable_of_finite _
  have hπ₂ : Measurable fun a : ι → α => (π (a i), π (a j)) :=
    (hπ.comp (measurable_pi_apply i)).prodMk (hπ.comp (measurable_pi_apply j))
  have he' : Function.Injective e := fun r r' h => by
    simpa only [he, Option.some.injEq] using congrArg ρ h
  have hint : Integrable (fun a : ι → α => f ω₀ (fun r => a (e r)) * C[π (a i), π (a j)])
      (Measure.pi fun _ : ι => μ₀ ω₀) :=
    ((measurePreserving_pi_comp_injective (μ₀ ω₀) he').integrable_comp_of_integrable hf).mul_bdd
      (hCm.comp hπ₂).aestronglyMeasurable (ae_of_all _ fun a => hK (π (a i), π (a j)))
  refine (abs_integral_integral_pi_tilted_prod_le_of_abs_le_mul_fst γ[K_sh] (μ₀ ω₀) γ[K_aux]
    (V := fun w q => u (S[s, w, q])) (fun w => hu.continuous.measurable.comp
      (measurable_rotation_field hπ X_sh Y_sh X_aux Y_aux s w)) (fun w q => hB _)
    Function.injective_id hint hM hJ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← integral_pi_comp_injective (μ₀ ω₀) hρ _ hint.abs.aestronglyMeasurable]
  simpa only [he] using hQ (ρ i) (ρ j) (hρ.ne hij)

omit [MeasurableSpace Ω₀] in
include hπ hu hB hM₀ hM₁ hD₁ in
/-- The four groups of covariance terms are bounded by the old Gibbs averages of `|f C|`. -/
private theorem abs_rotation_covariance_le {ω₀ : Ω₀}
    (hf : Integrable (f ω₀) (Measure.pi fun _ : R => μ₀ ω₀)) {Q : ℝ}
    (hQ : ∀ i j : Option (Option R), i ≠ j → ∫ a : Option (Option R) → α,
      |f ω₀ (fun r => a (some (some r))) * C[π (a i), π (a j)]|
        ∂(Measure.pi fun _ : Option (Option R) => μ₀ ω₀) ≤ Q) (s : ℝ) :
    |covGroups[ω₀, s]| ≤ ((Fintype.card R : ℝ) + 1) ^ 2 * (1 + D₁) ^ 2 *
      (∏ r, (M₀ r + (M₁ r + M₀ r * D₁))) * Real.exp (2 * ((Fintype.card R : ℝ) + 2) * B) * Q := by
  obtain ⟨hP, hprod, hprod_i, hprod_ij⟩ := abs_prod_tiltedDeriv_le hM₀ hM₁ hD₁
  have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hQ0 : 0 ≤ Q := (integral_nonneg fun _ => abs_nonneg _).trans
    (hQ (some none) none (Option.some_ne_none none))
  set P := ∏ r, (M₀ r + (M₁ r + M₀ r * D₁))
  set n : ℝ := (Fintype.card R : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hpair := fun {ι : Type _} [Fintype ι] {e : R → ι} {ρ : ι → Option (Option R)}
      (hρ : Function.Injective ρ) (he : ∀ r, ρ (e r) = some (some r)) {i j : ι}
      (hij : i ≠ j) {M : ℝ} (hM : 0 ≤ M) {J : (K_sh → ℝ) → (ι → α × (K_aux → ℝ)) → ℝ} =>
    abs_integral_integral_rotation_pair_le μ₀ π hπ X_sh Y_sh X_aux Y_aux hu hB hf hQ s hρ he hij hM
      (J := J)
  have hexp {m : ℕ} {M c : ℝ} (hM : 0 ≤ M) (hm : (m : ℝ) ≤ n + 2)
      (h : c ≤ M * Real.exp (2 * (m : ℝ) * B) * Q) : c ≤ M * Real.exp (2 * (n + 2) * B) * Q :=
    h.trans (by gcongr)
  have h0 {x p : ℝ} (hp : |p| ≤ P) : |x * p| ≤ P * |x| :=
    (abs_mul_le_mul_of_abs_le le_rfl hp).trans_eq (mul_comm _ _)
  have h1 {x y N z : ℝ} (hx : |x| ≤ N * z) (hy : |y| ≤ D₁) : |x * y| ≤ N * D₁ * z :=
    (abs_mul_le_mul_of_abs_le hx hy).trans_eq (by ring)
  have hsome := Option.some_injective (Option R)
  refine (Finset.abs_replica_groups_le _ _ _ _ (by positivity)
    (fun i j hij => hexp hP (by linarith) (hpair (e := id)
      (hsome.comp (Option.some_injective R)) (fun _ => rfl) hij hP fun w σ =>
      h0 (hprod_ij i j hij fun r => S[s, w, σ r])))
    (fun i => hexp (mul_nonneg hP hD0) (by simp [n]) (hpair hsome (fun _ => rfl)
      (Option.some_ne_none i) (mul_nonneg hP hD0) fun w σ =>
        h1 (h0 (hprod_i i fun r => S[s, w, σ (some r)])) (hD₁ _)))
    (fun j => hexp (mul_nonneg hP hD0) (by simp [n]) (hpair hsome (fun _ => rfl)
      (Option.some_ne_none j).symm (mul_nonneg hP hD0) fun w σ =>
        h1 (h0 (hprod_i j fun r => S[s, w, σ (some r)])) (hD₁ _)))
    (hexp (mul_nonneg (mul_nonneg hP hD0) hD0) (by simp [n]; norm_num [add_assoc])
      (hpair Function.injective_id (fun _ => rfl) (Option.some_ne_none none)
        (mul_nonneg (mul_nonneg hP hD0) hD0) fun w σ =>
          h1 (h1 (h0 (hprod fun r => S[s, w, σ (some (some r))])) (hD₁ _)) (hD₁ _)))).trans ?_
  have h2 : 0 ≤ P * Real.exp (2 * (n + 2) * B) * Q := by positivity
  have h3 : n ^ 2 + 2 * n ^ 2 * D₁ + n * (n + 1) * D₁ ^ 2 ≤ (n + 1) ^ 2 * (1 + D₁) ^ 2 := by
    have h4 : 0 ≤ (2 * n + 1) * (1 + 2 * D₁) + (n + 1) * D₁ ^ 2 := by positivity
    linear_combination h4
  exact (le_of_eq (by simp only [n]; ring)).trans
    ((mul_le_mul_of_nonneg_right h3 h2).trans_eq (by ring))

omit [DecidableEq R] in
include hπ horth_sh horth_aux hvar hu hu₂ hB hD₁ hD₂ hψd hψ₂d hM₀ hM₁ hM₂ in
/-- **The rotation derivative is bounded by averages of `|f C|`.** Let `∏ r, ψ r (S r)` be
multiplied by an old observable `f`. The derivative of the average in the angle is
`sin s cos s * z`, where `|z|` is at most a constant times `∫ Q`, if `Q ω₀` bounds the old Gibbs
average of `|f C|` for the disorder `ω₀` and every pair of the replicas of `f` and two fresh ones.
Here `C` is the difference of the shared covariances of `Y` and `X` at the two replicas. The
constant depends only on the number of replicas and on the bounds for `u`, `u'`, `ψ r` and
`(ψ r)'`. -/
theorem exists_hasDerivAt_integral_integral_gaussian_tilted_rotation_abs_le_of_pair_le
    (hf_mem : ∀ᵐ ω₀ ∂P₀, Integrable (f ω₀) (Measure.pi fun _ : R => μ₀ ω₀))
    (hf_int : Integrable (fun ω₀ => ∫ a, |f ω₀ a| ∂(Measure.pi fun _ : R => μ₀ ω₀)) P₀)
    {Q : Ω₀ → ℝ} (hQi : Integrable Q P₀)
    (hQ : ∀ᵐ ω₀ ∂P₀, ∀ i j : Option (Option R), i ≠ j → ∫ a : Option (Option R) → α,
      |f ω₀ (fun r => a (some (some r))) *
        (Y_sh (π (a i)) ⬝ᵥ Y_sh (π (a j)) - X_sh (π (a i)) ⬝ᵥ X_sh (π (a j)))|
        ∂(Measure.pi fun _ : Option (Option R) => μ₀ ω₀) ≤ Q ω₀)
    (hGm : ∀ s, AEStronglyMeasurable (fun ω₀ => avg[ω₀, s]) P₀) (s₀ : ℝ) :
    ∃ z, HasDerivAt (fun s => ∫ ω₀, avg[ω₀, s] ∂P₀) (Real.sin s₀ * Real.cos s₀ * z) s₀ ∧
      |z| ≤ ((Fintype.card R : ℝ) + 1) ^ 2 * (1 + D₁) ^ 2 *
        (∏ r, (M₀ r + (M₁ r + M₀ r * D₁))) * Real.exp (2 * ((Fintype.card R : ℝ) + 2) * B) *
          ∫ ω₀, Q ω₀ ∂P₀ := by
  classical
  refine ⟨_, hasDerivAt_integral_integral_gaussian_tilted_rotation_ibp P₀ μ₀ π hπ X_sh Y_sh X_aux
    Y_aux horth_sh horth_aux hvar hu hu₂ hB hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hf_mem hf_int hGm s₀, ?_⟩
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hQi.const_mul _) ?_
  filter_upwards [hf_mem, hQ] with ω₀ hf h
  exact (Real.norm_eq_abs _).trans_le (abs_rotation_covariance_le μ₀ π hπ X_sh Y_sh X_aux Y_aux
    hu hB hD₁ ψ hM₀ hM₁ hf h s₀)

omit [DecidableEq R] in
include hπ horth_sh horth_aux hvar hu hu₂ hB hD₁ hD₂ hψd hψ₂d hM₀ hM₁ hM₂ in
/-- **The rotation derivative is quadratically small.** Let `∏ r, ψ r (S r)` be multiplied by an
old observable `f`. The derivative of the average in the angle is `sin s cos s * z`, where `|z|` is
at most a constant times the mean of `𝔼 ⟨f²⟩` and `𝔼 ⟨C²⟩`, and `C` is the difference of the shared
covariances of `Y` and `X` at two replicas. The constant depends only on the number of replicas and
on the bounds for `u`, `u'`, `ψ r` and `(ψ r)'`. -/
theorem exists_hasDerivAt_integral_integral_gaussian_tilted_rotation_abs_le
    (hf_mem : ∀ᵐ ω₀ ∂P₀, MemLp (f ω₀) 2 (Measure.pi fun _ : R => μ₀ ω₀))
    (hf_int : Integrable (fun ω₀ => ∫ a, |f ω₀ a| ∂(Measure.pi fun _ : R => μ₀ ω₀)) P₀)
    (hf_sq : Integrable (fun ω₀ => ∫ a, f ω₀ a ^ 2 ∂(Measure.pi fun _ : R => μ₀ ω₀)) P₀)
    (hC_sq : Integrable (fun ω₀ => ∫ a : Fin 2 → α, (Y_sh (π (a 0)) ⬝ᵥ Y_sh (π (a 1)) -
      X_sh (π (a 0)) ⬝ᵥ X_sh (π (a 1))) ^ 2 ∂(Measure.pi fun _ : Fin 2 => μ₀ ω₀)) P₀)
    (hGm : ∀ s, AEStronglyMeasurable (fun ω₀ => avg[ω₀, s]) P₀) (s₀ : ℝ) :
    ∃ z, HasDerivAt (fun s => ∫ ω₀, avg[ω₀, s] ∂P₀) (Real.sin s₀ * Real.cos s₀ * z) s₀ ∧
      |z| ≤ ((Fintype.card R : ℝ) + 1) ^ 2 * (1 + D₁) ^ 2 *
        (∏ r, (M₀ r + (M₁ r + M₀ r * D₁))) * Real.exp (2 * ((Fintype.card R : ℝ) + 2) * B) *
          (((∫ ω₀, ∫ a, f ω₀ a ^ 2 ∂(Measure.pi fun _ : R => μ₀ ω₀) ∂P₀) +
            ∫ ω₀, ∫ a : Fin 2 → α, (Y_sh (π (a 0)) ⬝ᵥ Y_sh (π (a 1)) -
              X_sh (π (a 0)) ⬝ᵥ X_sh (π (a 1))) ^ 2 ∂(Measure.pi fun _ : Fin 2 => μ₀ ω₀) ∂P₀) /
            2) := by
  rw [← integral_add hf_sq hC_sq, ← integral_div]
  refine exists_hasDerivAt_integral_integral_gaussian_tilted_rotation_abs_le_of_pair_le P₀ μ₀ π hπ
    X_sh Y_sh X_aux Y_aux horth_sh horth_aux hvar hu hu₂ hB hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂
    (hf_mem.mono fun _ h => h.integrable one_le_two) hf_int ((hf_sq.add hC_sq).div_const 2)
    (hf_mem.mono fun ω₀ h i j hij => ?_) hGm s₀
  have he : Function.Injective fun r : R => some (some r) :=
    (Option.some_injective _).comp (Option.some_injective R)
  have hp : Function.Injective (![i, j] : Fin 2 → Option (Option R)) :=
    Matrix.injective_pair_iff_ne.2 hij
  obtain ⟨K, hK⟩ := exists_abs_le_of_finite fun p : L × L => C[Prod.fst p, Prod.snd p] ^ 2
  have hCm : Measurable fun p : L × L => C[Prod.fst p, Prod.snd p] ^ 2 := measurable_of_finite _
  have hC : Integrable (fun a : Fin 2 → α => C[π (a 0), π (a 1)] ^ 2)
      (Measure.pi fun _ : Fin 2 => μ₀ ω₀) :=
    Integrable.of_bound (hCm.comp ((hπ.comp (measurable_pi_apply 0)).prodMk
      (hπ.comp (measurable_pi_apply 1)))).aestronglyMeasurable K (ae_of_all _ fun a =>
        hK (π (a 0), π (a 1)))
  have h1 := (measurePreserving_pi_comp_injective (μ₀ ω₀) he).integrable_comp_of_integrable
    h.integrable_sq
  have h2 := (measurePreserving_pi_comp_injective (μ₀ ω₀) hp).integrable_comp_of_integrable hC
  simp only [Pi.add_apply]
  rw [← integral_pi_comp_injective (μ₀ ω₀) he _ h.integrable_sq.aestronglyMeasurable,
    ← integral_pi_comp_injective (μ₀ ω₀) hp _ hC.aestronglyMeasurable]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ((h1.add h2).div_const 2)
    (ae_of_all _ fun a => ?_)).trans_eq
      ((integral_div _ _).trans (congrArg (· / 2) (integral_add h1 h2)))
  dsimp only
  rw [abs_mul, le_div_iff₀' zero_lt_two, ← mul_assoc]
  refine (two_mul_le_add_sq _ _).trans_eq ?_
  rw [sq_abs, sq_abs]
  rfl

end RandomOldSystem

end ProbabilityTheory

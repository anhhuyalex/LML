/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TiltedSteinRatio
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaComparison
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv

/-!
# Disorder-averaged rotation derivative and Hölder bounds for replica Gibbs states

Model-free tools averaging the Gaussian rotation derivative-and-integration-by-parts identity
`hasDerivAt_integral_gaussian_tilted_rotation_ibp` over an arbitrary outer probability space
`(Ω₀, P₀)` of old disorders, and bounding the resulting replica pair averages by Hölder's
inequality (both for interior conjugate exponents `Real.HolderConjugate p q` and for the endpoints
`(1, ∞)` and `(∞, 1)`).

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
  have : IsProbabilityMeasure ((μ₀.prod γ).tilted V) :=
    isProbabilityMeasure_tilted_of_ae_le hVm.aemeasurable
      (ae_of_all _ fun q => le_of_abs_le (hVb q))
  have hmp_prod := measurePreserving_arrowProdEquivProdArrow α β ι (fun _ => μ₀) (fun _ => γ)
  have hmp_e := measurePreserving_pi_comp_injective μ₀ he
  have hf_a : Integrable (fun a : ι → α => |f (fun r => a (e r))|)
      (Measure.pi fun _ : ι => μ₀) :=
    hmp_e.integrable_comp_of_integrable hfi.abs
  have hf_prod : Integrable (fun p : (ι → α) × (ι → β) => |f (fun r => p.1 (e r))|)
      ((Measure.pi fun _ : ι => μ₀).prod (Measure.pi fun _ : ι => γ)) :=
    hf_a.comp_fst (Measure.pi fun _ : ι => γ)
  have hf_ι : Integrable (fun σ : ι → α × β => |f (fun r => (σ (e r)).1)|)
      (Measure.pi fun _ : ι => μ₀.prod γ) :=
    hmp_prod.integrable_comp_of_integrable
      (g := fun p : (ι → α) × (ι → β) => |f (fun r => p.1 (e r))|) hf_prod
  have hf_ι_int : ∫ σ : ι → α × β, |f (fun r => (σ (e r)).1)|
      ∂(Measure.pi fun _ : ι => μ₀.prod γ) =
      ∫ a, |f a| ∂(Measure.pi fun _ : R => μ₀) := by
    have h1 := integral_pi_prod_smul (ι := ι) μ₀ γ
      (fun a => |f (fun r => a (e r))|) (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h1
    exact h1.trans (integral_pi_comp_injective μ₀ he (fun a => |f a|) hfi.abs.aestronglyMeasurable)
  have hcomp := integral_pi_tilted_le_exp_mul_of_abs_sub_le (ι := ι) (μ := μ₀.prod γ)
    (E₀ := 0) (E₁ := V) (by simp) (by simpa using hVm)
    (C := B) (fun q => by simpa using hVb q)
    (Y := fun σ : ι → α × β => |f (fun r => (σ (e r)).1)|)
    (fun _ => abs_nonneg _) (by simpa [tilted_zero] using hf_ι)
  simp only [tilted_zero, hf_ι_int] at hcomp
  have hf_tilt : Integrable (fun σ : ι → α × β => |f (fun r => (σ (e r)).1)|)
      (Measure.pi fun _ : ι => (μ₀.prod γ).tilted V) := by
    have hE_sum_m : Measurable fun σ : ι → α × β => ∑ r, V (σ r) :=
      Finset.measurable_sum _ fun r _ => hVm.comp (measurable_pi_apply r)
    rw [pi_tilted_eq_tilted_pi]
    exact integrable_tilted_of_ae_le (C := (Fintype.card ι : ℝ) * B) hE_sum_m.aemeasurable
      (ae_of_all _ fun σ => (Finset.sum_le_sum fun r _ => le_of_abs_le (hVb _)).trans_eq (by simp))
      hf_ι
  exact ⟨hf_tilt, hcomp⟩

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
  refine abs_integral_le_of_forall_abs_le ρ fun w => ?_
  obtain ⟨hf_tilt, hcomp⟩ := integrable_pi_tilted_prod_fst_abs_and_le μ₀ γ (hVm w) (hVb w) he hfi
  refine (norm_integral_le_of_norm_le (hf_tilt.const_mul M)
    (ae_of_all _ fun σ => (Real.norm_eq_abs _).trans_le (hJ w σ))).trans ?_
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcomp hM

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

/-- One bound for the products of the factors `ψ r` in which no factor, one factor or two factors
are replaced by the derivative `ψ r' + ψ r u'` relative to `exp u`. -/
private theorem exists_abs_prod_tiltedDeriv_le {R : Type*} [Fintype R] [DecidableEq R]
    {ψ : R → ℝ → ℝ} {u : ℝ → ℝ} {M₀ M₁ : R → ℝ} {D₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r) (hD₁ : ∀ x, |deriv u x| ≤ D₁) :
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    ∃ P, 0 ≤ P ∧ (∀ x : R → ℝ, |∏ r, ψ r (x r)| ≤ P) ∧
      (∀ i, ∀ x : R → ℝ, |ψ_d i (x i) * ∏ r ∈ Finset.univ.erase i, ψ r (x r)| ≤ P) ∧
      ∀ i j, i ≠ j → ∀ x : R → ℝ, |ψ_d i (x i) * ψ_d j (x j) *
        ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (x r)| ≤ P := by
  intro ψ_d
  have h0 r : 0 ≤ M₀ r := (abs_nonneg _).trans (hM₀ r 0)
  have h1 r : 0 ≤ M₁ r + M₀ r * D₁ := add_nonneg ((abs_nonneg _).trans (hM₁ r 0))
    (mul_nonneg (h0 r) ((abs_nonneg _).trans (hD₁ 0)))
  let M_ψ (r : R) : ℝ := M₀ r + (M₁ r + M₀ r * D₁)
  have hψ_d r x : |ψ_d r x| ≤ M_ψ r := ((abs_add_le _ _).trans (add_le_add (hM₁ r x)
    (abs_mul_le_mul_of_abs_le (hM₀ r x) (hD₁ x)))).trans (le_add_of_nonneg_left (h0 r))
  have hprod (s : Finset R) (x : R → ℝ) : |∏ r ∈ s, ψ r (x r)| ≤ ∏ r ∈ s, M_ψ r :=
    s.abs_prod_le_prod fun r _ => (hM₀ r _).trans (le_add_of_nonneg_right (h1 r))
  refine ⟨∏ r, M_ψ r, Finset.prod_nonneg fun r _ => add_nonneg (h0 r) (h1 r), hprod _,
    fun i x => (abs_mul_le_mul_of_abs_le (hψ_d i _) (hprod _ x)).trans_eq
      (Finset.mul_prod_erase _ M_ψ (Finset.mem_univ i)), fun i j hij x => ?_⟩
  rw [mul_assoc, ← Finset.mul_prod_erase _ M_ψ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ M_ψ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  exact abs_mul_le_mul_of_abs_le (hψ_d i _) (abs_mul_le_mul_of_abs_le (hψ_d j _) (hprod _ x))

/-- **Disorder-averaged Gaussian rotation derivative and integration by parts.** Averaging
`hasDerivAt_integral_gaussian_tilted_rotation_ibp` over an outer measure `P₀` uses integrability of
almost every section `f ω₀` under `pi(μ₀ ω₀)`, integrability of its first absolute moment under
`P₀`, and almost-everywhere measurability of the quenched expectation at every angle. -/
theorem hasDerivAt_integral_integral_gaussian_tilted_rotation_ibp
    {Ω₀ α L K_sh K_aux R : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α]
    [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [Fintype K_sh] [Fintype K_aux] [Fintype R] [DecidableEq R]
    (P₀ : Measure Ω₀)
    (μ₀ : Ω₀ → Measure α) [∀ ω₀, IsProbabilityMeasure (μ₀ ω₀)]
    (π : α → L) (hπ : Measurable π)
    (X_sh Y_sh : L → K_sh → ℝ) (X_aux Y_aux : L → K_aux → ℝ)
    (horth_sh : ∀ m m', X_sh m ⬝ᵥ Y_sh m' = 0)
    (horth_aux : ∀ m m', X_aux m ⬝ᵥ Y_aux m' = 0)
    (hvar : ∀ m, X_sh m ⬝ᵥ X_sh m + X_aux m ⬝ᵥ X_aux m =
      Y_sh m ⬝ᵥ Y_sh m + Y_aux m ⬝ᵥ Y_aux m)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    {B D₁ D₂ : ℝ} (hB : ∀ x, |u x| ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    {M₀ M₁ M₂ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂ r)
    {f : Ω₀ → (R → α) → ℝ}
    (hf_mem : ∀ᵐ ω₀ ∂P₀, Integrable (f ω₀) (Measure.pi fun _ : R => μ₀ ω₀))
    (hf_int : Integrable (fun ω₀ => ∫ a, |f ω₀ a| ∂(Measure.pi fun _ : R => μ₀ ω₀)) P₀)
    (hGm : ∀ s, AEStronglyMeasurable
      (fun ω₀ => ∫ w : K_sh → ℝ, ∫ σ : R → α × (K_aux → ℝ),
        f ω₀ (fun r => (σ r).1) * ∏ r, ψ r
          (Real.cos s * (X_sh (π (σ r).1) ⬝ᵥ w + X_aux (π (σ r).1) ⬝ᵥ (σ r).2) +
            Real.sin s * (Y_sh (π (σ r).1) ⬝ᵥ w + Y_aux (π (σ r).1) ⬝ᵥ (σ r).2))
        ∂(Measure.pi fun _ : R =>
          ((μ₀ ω₀).prod (Measure.pi fun _ : K_aux => gaussianReal 0 1)).tilted
            (fun q => u (Real.cos s * (X_sh (π q.1) ⬝ᵥ w + X_aux (π q.1) ⬝ᵥ q.2) +
              Real.sin s * (Y_sh (π q.1) ⬝ᵥ w + Y_aux (π q.1) ⬝ᵥ q.2))))
        ∂(Measure.pi fun _ : K_sh => gaussianReal 0 1)) P₀)
    (s₀ : ℝ) :
    let γ_sh := Measure.pi fun _ : K_sh => gaussianReal 0 1
    let γ_aux := Measure.pi fun _ : K_aux => gaussianReal 0 1
    let S (s : ℝ) (w : K_sh → ℝ) (q : α × (K_aux → ℝ)) : ℝ :=
      Real.cos s * (X_sh (π q.1) ⬝ᵥ w + X_aux (π q.1) ⬝ᵥ q.2) +
        Real.sin s * (Y_sh (π q.1) ⬝ᵥ w + Y_aux (π q.1) ⬝ᵥ q.2)
    let C_cov (m m' : L) : ℝ := Y_sh m ⬝ᵥ Y_sh m' - X_sh m ⬝ᵥ X_sh m'
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    let D_ω (s : ℝ) (ω₀ : Ω₀) : ℝ :=
      (∑ i : R, ∑ j ∈ Finset.univ.erase i,
        ∫ w, ∫ σ : R → α × (K_aux → ℝ),
          f ω₀ (fun r => (σ r).1) * C_cov (π (σ i).1) (π (σ j).1) *
            (ψ_d i (S s w (σ i)) * ψ_d j (S s w (σ j)) *
              ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S s w (σ r)))
          ∂(Measure.pi fun _ : R => ((μ₀ ω₀).prod γ_aux).tilted (fun q => u (S s w q))) ∂γ_sh) -
      (Fintype.card R : ℝ) * ∑ i : R,
        ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
          f ω₀ (fun r => (σ (some r)).1) * C_cov (π (σ (some i)).1) (π (σ none).1) *
            (ψ_d i (S s w (σ (some i))) *
              ∏ r ∈ Finset.univ.erase i, ψ r (S s w (σ (some r)))) *
            deriv u (S s w (σ none))
          ∂(Measure.pi fun _ : Option R =>
            ((μ₀ ω₀).prod γ_aux).tilted (fun q => u (S s w q))) ∂γ_sh -
      (Fintype.card R : ℝ) * ∑ j : R,
        ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
          f ω₀ (fun r => (σ (some r)).1) * C_cov (π (σ none).1) (π (σ (some j)).1) *
            (ψ_d j (S s w (σ (some j))) *
              ∏ r ∈ Finset.univ.erase j, ψ r (S s w (σ (some r)))) *
            deriv u (S s w (σ none))
          ∂(Measure.pi fun _ : Option R =>
            ((μ₀ ω₀).prod γ_aux).tilted (fun q => u (S s w q))) ∂γ_sh +
      (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
        ∫ w, ∫ σ : Option (Option R) → α × (K_aux → ℝ),
          f ω₀ (fun r => (σ (some (some r))).1) * C_cov (π (σ (some none)).1) (π (σ none).1) *
            (∏ r : R, ψ r (S s w (σ (some (some r))))) *
            deriv u (S s w (σ (some none))) * deriv u (S s w (σ none))
          ∂(Measure.pi fun _ : Option (Option R) =>
            ((μ₀ ω₀).prod γ_aux).tilted (fun q => u (S s w q))) ∂γ_sh
    HasDerivAt
      (fun s => ∫ ω₀, ∫ w, ∫ σ : R → α × (K_aux → ℝ),
          f ω₀ (fun r => (σ r).1) * ∏ r, ψ r (S s w (σ r))
          ∂(Measure.pi fun _ : R => ((μ₀ ω₀).prod γ_aux).tilted (fun q => u (S s w q)))
          ∂γ_sh ∂P₀)
      (Real.sin s₀ * Real.cos s₀ * ∫ ω₀, D_ω s₀ ω₀ ∂P₀)
      s₀ := by
  intro γ_sh γ_aux S C_cov ψ_d D_ω
  have hV s w : Measurable fun q : α × (K_aux → ℝ) => u (S s w q) :=
    hu.continuous.measurable.comp (measurable_rotation_field hπ X_sh Y_sh X_aux Y_aux s w)
  obtain ⟨M_cov, hM_cov, hcov⟩ : ∃ M, 0 ≤ M ∧ ∀ m m', |C_cov m m'| ≤ M := by
    obtain ⟨M, hM⟩ := exists_abs_le_of_finite fun p : L × L => C_cov p.1 p.2
    exact ⟨|M|, abs_nonneg M, fun m m' => (hM (m, m')).trans (le_abs_self M)⟩
  have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  obtain ⟨P, hP, hprod, hprod_i, hprod_ij⟩ := exists_abs_prod_tiltedDeriv_le hM₀ hM₁ hD₁
  set M := M_cov * P
  have hM : 0 ≤ M := mul_nonneg hM_cov hP
  have hbase {F c m m' p} (hc : |p| ≤ P) (hC : c = C_cov m m') : |F * c * p| ≤ M * |F| :=
    (abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le le_rfl (hC ▸ hcov m m')) hc).trans_eq
      (by ring)
  have hstep {x y N F : ℝ} (hx : |x| ≤ N * F) (hy : |y| ≤ D₁) : |x * y| ≤ N * D₁ * F :=
    (abs_mul_le_mul_of_abs_le hx hy).trans_eq (by ring)
  -- the four groups are bounded by the first moment of the old observable
  obtain ⟨K_dom, hK⟩ : ∃ K, ∀ ω₀, Integrable (f ω₀) (Measure.pi fun _ : R => μ₀ ω₀) →
      ∀ s, |D_ω s ω₀| ≤ K * ∫ a, |f ω₀ a| ∂(Measure.pi fun _ : R => μ₀ ω₀) := by
    have hbound {ω₀} (hfi : Integrable (f ω₀) (Measure.pi fun _ : R => μ₀ ω₀)) s :=
      fun {ι : Type _} [Fintype ι] {e : R → ι} (he : Function.Injective e) {M : ℝ} (hM : 0 ≤ M)
          {J : (K_sh → ℝ) → (ι → α × (K_aux → ℝ)) → ℝ} =>
        abs_integral_integral_pi_tilted_prod_le_of_abs_le_mul_fst (J := J) γ_sh (μ₀ ω₀) γ_aux
          (hV s) (fun w q => hB _) he hfi hM
    let n : ℝ := Fintype.card R
    refine ⟨n ^ 2 * (M * Real.exp (2 * n * B)) +
      n ^ 2 * (M * D₁ * Real.exp (2 * (Fintype.card (Option R) : ℝ) * B)) +
      n ^ 2 * (M * D₁ * Real.exp (2 * (Fintype.card (Option R) : ℝ) * B)) + n * (n + 1) *
        (M * D₁ * D₁ * Real.exp (2 * (Fintype.card (Option (Option R)) : ℝ) * B)),
      fun ω₀ hfi s => ?_⟩
    refine (Finset.abs_replica_groups_le _ _ _ _ (by positivity)
      (fun i j hij => hbound hfi s Function.injective_id hM fun w σ =>
        hbase (hprod_ij i j hij fun r => S s w (σ r)) rfl)
      (fun i => hbound hfi s (Option.some_injective R) (mul_nonneg hM hD0) fun w σ =>
        hstep (hbase (hprod_i i fun r => S s w (σ (some r))) rfl) (hD₁ _))
      (fun j => hbound hfi s (Option.some_injective R) (mul_nonneg hM hD0) fun w σ =>
        hstep (hbase (hprod_i j fun r => S s w (σ (some r))) rfl) (hD₁ _))
      (hbound hfi s ((Option.some_injective _).comp (Option.some_injective R))
        (mul_nonneg (mul_nonneg hM hD0) hD0) fun w σ =>
        hstep (hstep (hbase (hprod fun r => S s w (σ (some (some r)))) rfl) (hD₁ _))
          (hD₁ _))).trans_eq ?_
    ring
  have hG_deriv : ∀ᵐ ω₀ ∂P₀, ∀ s, HasDerivAt (fun s' => ∫ w, ∫ σ : R → α × (K_aux → ℝ),
      f ω₀ (fun r => (σ r).1) * ∏ r, ψ r (S s' w (σ r))
      ∂(Measure.pi fun _ : R => ((μ₀ ω₀).prod γ_aux).tilted (fun q => u (S s' w q))) ∂γ_sh)
      (Real.sin s * Real.cos s * D_ω s ω₀) s := hf_mem.mono fun ω₀ hfi s =>
    hasDerivAt_integral_gaussian_tilted_rotation_ibp (μ₀ ω₀) π hπ X_sh Y_sh X_aux Y_aux
      horth_sh horth_aux hvar hu hu₂ hB hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hfi s
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P₀) Filter.univ_mem
    (Filter.Eventually.of_forall hGm) ((hf_int.const_mul
      (P * Real.exp (2 * (Fintype.card R : ℝ) * B))).mono' (hGm s₀)
      (hf_mem.mono fun ω₀ hfi => abs_integral_integral_pi_tilted_prod_le_of_abs_le_mul_fst γ_sh
        (μ₀ ω₀) γ_aux (hV s₀) (fun w q => hB _) Function.injective_id hfi hP
        fun w σ => (abs_mul_le_mul_of_abs_le le_rfl (hprod fun r => S s₀ w (σ r))).trans_eq
          (mul_comm _ _)))
    (aestronglyMeasurable_of_hasDerivAt_param (hG_deriv.mono fun _ hω => hω s₀) hGm)
    (hf_mem.mono fun ω₀ hfi s _ => (abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le
      (Real.abs_sin_le_one s) (Real.abs_cos_le_one s)) (hK ω₀ hfi s)))
    ((hf_int.const_mul K_dom).const_mul (1 * 1))
    (hG_deriv.mono fun _ hω s _ => hω s)).2.congr_deriv (integral_const_mul _ _)

end ProbabilityTheory

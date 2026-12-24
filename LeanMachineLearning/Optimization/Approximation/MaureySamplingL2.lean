/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Approximation.MaureySampling

/-!
# Maurey's sampling lemma in `L₂(P)`

Let `F w` be functions in `L₂(P)` that depend on a random parameter `w` with law `ν`, and let
`f x = ∫ F w x dν(w)`. If `‖F w‖² ≤ C` in `L₂(P)` for almost all `w`, then for every `k ≥ 1` there
are parameters `w₁, …, w_k` with `‖f - (1/k) ∑ᵢ F wᵢ‖² ≤ C / k` in `L₂(P)`. This is Lemma 3.1 of
Telgarsky's notes for the Hilbert space `L₂(P)`, stated with integrals.

## Main results

* `L2_mean_of_L2`: the mean `f` lies in `L₂(P)`.
* `pointwise_maurey_bound`: the bound for the expectation at one point `x`.
* `exists_le_integral_sq_of_mean`: the existence of the parameters, outside a given null set.

## References

* M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27, Section 3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Approximation.Sampling

/-! ### Maurey in `L₂(P)`, stated with integrals

Issue 1 of the notes: "what is the appropriate Hilbert space?  We'll use `⟪f, g⟫ = ∫ f g dP`."

Formally one could take `H := MeasureTheory.Lp ℝ 2 P` and feed it to `maureySampling`.  We
deliberately do *not*: `Lp` elements are a.e.-equivalence classes, and turning a family
`F : Ω_w → Ω_x → ℝ` into a *measurable* map `Ω_w → Lp ℝ 2 P` is a substantial amount of
bookkeeping that contributes nothing mathematically.

Instead we state Maurey's lemma for `L₂(P)` directly in terms of integrals.  Fubini reduces the
whole statement to the *scalar* variance-of-the-sample-mean identity, applied separately at each
`x`, which is much cheaper: for fixed `x` the samples `F(wᵢ)(x)` are iid reals with mean `f x`.
-/

section L2Maurey

variable {Ω_w : Type*} [MeasurableSpace Ω_w] {Ω_x : Type*} [MeasurableSpace Ω_x]

lemma iid_pi (ν : Measure Ω_w) [IsProbabilityMeasure ν]
    {k : ℕ} {H : Type*} [MeasurableSpace H] (V : Ω_w → H) (hV : Measurable V) :
    let Vᵢ := fun (i : Fin k) (ω : Fin k → Ω_w) => V (ω i)
    iIndepFun (m := fun _ => inferInstance) Vᵢ (Measure.pi fun _ => ν) ∧
    ∀ i, Measure.map (Vᵢ i) (Measure.pi fun _ => ν) = Measure.map V ν := by
  intro Vᵢ
  constructor
  · have h_meas : ∀ i : Fin k, Measurable (fun (ω : Ω_w) => ω) := fun _ => measurable_id
    have h_aemeas : ∀ i : Fin k, AEMeasurable (fun (ω : Ω_w) => ω) ν :=
      fun i => (h_meas i).aemeasurable
    have h_indep := iIndepFun_pi (μ := fun _ : Fin k => ν) (X := fun i ω => ω) h_aemeas
    have h_comp := iIndepFun.comp h_indep (fun _ => V) (fun _ => hV)
    exact h_comp
  · intro i
    have h : Vᵢ i = V ∘ (fun ω => ω i) := rfl
    rw [h, ← Measure.map_map hV (measurable_pi_apply i), Measure.pi_map_eval]
    simp [measure_univ, one_smul]


/-- **Maurey's lemma in `L₂(P)`, existence form.**
Let `ν` be a probability measure on a parameter space `Ω_w`, let `P` be a probability measure on
`Ω_x`, let `F w : Ω_x → ℝ` be an `L₂(P)` "atom" for each `w`, and suppose `f` is the mean of the
atoms, `f x = ∫ F w x dν(w)`.  If every atom has `L₂(P)` energy at most `C`, then for each `k ≥ 1`
there are `k` parameters `w₁, …, w_k`, all avoiding a prescribed `ν`-null set `N`, with

  `‖f - k⁻¹ ∑ᵢ F(wᵢ)‖²_{L₂(P)} ≤ C / k`.

**Informal proof.**  Work on the product space `Ω_w^k` with the product measure `ν^k`; write
`ω = (w₁, …, w_k)`.
1. *Fubini.*
     `𝔼_ω ∫_x (f x - k⁻¹ ∑ᵢ F(ωᵢ)(x))² dP(x) = ∫_x 𝔼_ω (f x - k⁻¹ ∑ᵢ F(ωᵢ)(x))² dP(x)`.
   The integrand is nonnegative and jointly measurable, so `MeasureTheory.integral_integral_swap`
   applies once integrability is known (it follows from the `L²` bound `hC`).
2. *Scalar Maurey, pointwise in `x`.*  Fix `x`.  Under `ν^k` the reals `Yᵢ := F(ωᵢ)(x)` are iid
   with mean `f x`, so the classical variance-of-the-sample-mean identity gives
     `𝔼_ω (f x - k⁻¹ ∑ᵢ Yᵢ)² = k⁻¹ (𝔼 Y² - (f x)²) ≤ k⁻¹ 𝔼_w F(w)(x)²`.
   This is `maureySampling` specialized to the one-dimensional Hilbert space `H := ℝ`, with
   `V := fun w => F w x` and `Vᵢ := fun ω => F (ω i) x`; the coordinate maps on a product measure
   are iid (`ProbabilityTheory.iIndepFun` for `Measure.pi`, plus `Measure.map_eval_pi`).
3. *Fubini again, and the energy bound.*
     `∫_x k⁻¹ ∫_w F(w)(x)² dν dP = k⁻¹ ∫_w (∫_x F(w)(x)² dP) dν ≤ k⁻¹ ∫_w C dν = C / k`,
   using `hC` and `ν` a probability measure.
4. *Probabilistic method, avoiding a null set.*  The map
     `ω ↦ ∫_x (f x - k⁻¹ ∑ᵢ F(ωᵢ)(x))² dP(x)`
   is `ν^k`-integrable, and the set `Ñ := ⋃ᵢ {ω | ωᵢ ∈ N}` is `ν^k`-null (finite union of null
   sets).  `MeasureTheory.exists_notMem_null_le_integral` then produces `ω ∉ Ñ` whose value is at
   most the mean, i.e. at most `C / k`.  Take `wᵢ := ωᵢ`; these avoid `N` by construction.

**Missing infrastructure.**  The only genuinely new ingredient is step 2's "coordinates of a
product measure are iid".  Mathlib has `MeasureTheory.Measure.pi`, `Measure.pi_pi`, and
`ProbabilityTheory.iIndepFun_pi`; wiring those into the hypotheses of `maureySampling` is the
main task, and is worth extracting as its own lemma
(`iid coordinates on `Measure.pi` satisfy `hVi_indep`, `hVi_map``), since
`maureySamplingExistence_of_iid` takes those hypotheses on faith (the equal means follow from
`hVi_map`). -/
private lemma memLp_pi_eval {Ω_w : Type*} [MeasurableSpace Ω_w] {ν : Measure Ω_w}
    [IsProbabilityMeasure ν]
    {k : ℕ} (i : Fin k) {g : Ω_w → ℝ} (hg : MemLp g 2 ν) :
    MemLp (fun ω : Fin k → Ω_w => g (ω i)) 2 (Measure.pi (fun _ : Fin k => ν)) := by
  have : (fun ω : Fin k → Ω_w => g (ω i)) = g ∘ (fun ω => ω i) := rfl
  rw [this]
  have hmap_i : Measure.map (fun ω : Fin k → Ω_w => ω i) (Measure.pi (fun _ : Fin k => ν)) =
    ν := by
    have h_eval : (fun ω : Fin k → Ω_w => ω i) = Function.eval i := rfl
    rw [h_eval, Measure.pi_map_eval]
    simp
  have hg_meas : AEStronglyMeasurable g (Measure.map (fun ω : Fin k → Ω_w => ω i)
        (Measure.pi (fun _ : Fin k => ν))) := by
    rw [hmap_i]
    exact hg.aestronglyMeasurable
  have h_meas_map : AEMeasurable (fun ω : Fin k → Ω_w => ω i) (Measure.pi (fun _ : Fin k => ν)) :=
        (measurable_pi_apply i).aemeasurable
  have h_mem : MemLp g 2 (Measure.map (fun ω => ω i) (Measure.pi (fun _ : Fin k => ν))) := by
    rw [hmap_i]
    exact hg
  exact (memLp_map_measure_iff hg_meas h_meas_map).mp h_mem

private lemma integral_pi_eval {Ω_w : Type*} [MeasurableSpace Ω_w] {ν : Measure Ω_w}
    [IsProbabilityMeasure ν]
    {k : ℕ} (i : Fin k) {g : Ω_w → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ ω : Fin k → Ω_w, g (ω i) ∂(Measure.pi (fun _ : Fin k => ν)) = ∫ w, g w ∂ν :=
  integral_comp_eval hg

private lemma map_pi_eval_eq {Ω_w : Type*} [MeasurableSpace Ω_w] {ν : Measure Ω_w}
    [IsProbabilityMeasure ν]
    {k : ℕ} (i j : Fin k) {g : Ω_w → ℝ} (hg : Measurable g) :
    Measure.map (fun ω : Fin k → Ω_w => g (ω i)) (Measure.pi (fun _ : Fin k => ν)) =
    Measure.map (fun ω : Fin k → Ω_w => g (ω j)) (Measure.pi (fun _ : Fin k => ν)) := by
  have hi : (fun ω : Fin k → Ω_w => g (ω i)) = g ∘ (fun ω => ω i) := rfl
  have hj : (fun ω : Fin k → Ω_w => g (ω j)) = g ∘ (fun ω => ω j) := rfl
  rw [hi, hj]
  have hmap_i : Measure.map (fun ω : Fin k → Ω_w => ω i) (Measure.pi (fun _ : Fin k => ν)) =
    ν := by
    have h_eval : (fun ω : Fin k → Ω_w => ω i) = Function.eval i := rfl
    rw [h_eval, Measure.pi_map_eval]
    simp
  have hmap_j : Measure.map (fun ω : Fin k → Ω_w => ω j) (Measure.pi (fun _ : Fin k => ν)) =
    ν := by
    have h_eval : (fun ω : Fin k → Ω_w => ω j) = Function.eval j := rfl
    rw [h_eval, Measure.pi_map_eval]
    simp
  rw [← Measure.map_map hg (measurable_pi_apply i : Measurable (fun ω : Fin k → Ω_w => ω i))]
  rw [← Measure.map_map hg (measurable_pi_apply j : Measurable (fun ω : Fin k → Ω_w => ω j))]
  rw [hmap_i, hmap_j]

private lemma memLp_uncurry_and_ae_memLp {Ω_w Ω_x : Type*} [MeasurableSpace Ω_w]
    [MeasurableSpace Ω_x]
    (ν : Measure Ω_w) [IsProbabilityMeasure ν] (P : Measure Ω_x) [IsFiniteMeasure P]
    (F : Ω_w → Ω_x → ℝ)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_L2 : ∀ w, MemLp (F w) 2 P)
    {C : ℝ} (hC : ∀ᵐ w ∂ν, ∫ x, F w x ^ 2 ∂P ≤ C) :
    MemLp (Function.uncurry F) 2 (ν.prod P) ∧
    (∫⁻ x, ∫⁻ w, ENNReal.ofReal (F w x ^ 2) ∂ν ∂P ≤ ENNReal.ofReal C) ∧
    (∀ᵐ x ∂P, MemLp (fun w => F w x) 2 ν) := by
  have hF2_int (w : Ω_w) : Integrable (fun x => F w x ^ 2) P :=
    (memLp_two_iff_integrable_sq (hF_L2 w).aestronglyMeasurable).mp (hF_L2 w)
  have hF2_lintegral (w : Ω_w) : ∫⁻ x, ENNReal.ofReal (F w x ^ 2) ∂P =
    ENNReal.ofReal (∫ x, F w x ^ 2 ∂P) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF2_int w)
        (ae_of_all P (fun x => sq_nonneg (F w x)))]
  have hC_ofReal : ∀ᵐ w ∂ν, ENNReal.ofReal (∫ x, F w x ^ 2 ∂P) ≤ ENNReal.ofReal C := by
    filter_upwards [hC] with w hw using ENNReal.ofReal_le_ofReal hw
  have hF_uncurry_L2 : MemLp (Function.uncurry F) 2 (ν.prod P) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top
      (by norm_num) (by norm_num) hF_meas.aestronglyMeasurable]
    have h_enorm : (fun p : Ω_w × Ω_x => eNorm (Function.uncurry F p) ^ ENNReal.toReal 2) =
      fun p => ENNReal.ofReal (F p.1 p.2 ^ 2) := by
      ext ⟨w, x⟩
      dsimp [Function.uncurry]
      rw [eNorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
      congr 1
      have h2 : ENNReal.toReal 2 = 2 := rfl
      rw [h2, Real.rpow_two, sq_abs]
    rw [h_enorm]
    rw [lintegral_prod _ (by fun_prop)]
    simp_rw [hF2_lintegral]
    have h_le := lintegral_mono_ae hC_ofReal
    refine h_le.trans_lt ?_
    simp [measure_univ]
  have hF_sec_meas (x : Ω_x) : Measurable (fun w => F w x) := by
    have : (fun w => F w x) = (Function.uncurry F) ∘ (fun w => (w, x)) := rfl
    rw [this]
    exact hF_meas.comp (Measurable.prodMk measurable_id measurable_const)
  have h_swap : ∫⁻ x, ∫⁻ w, ENNReal.ofReal (F w x ^ 2) ∂ν ∂P =
    ∫⁻ w, ∫⁻ x, ENNReal.ofReal (F w x ^ 2) ∂P ∂ν := by
    exact lintegral_lintegral_swap (by fun_prop : AEMeasurable
        (fun p : Ω_x × Ω_w => ENNReal.ofReal (F p.2 p.1 ^ 2)) (P.prod ν))
  have h_swap_le : ∫⁻ x, ∫⁻ w, ENNReal.ofReal (F w x ^ 2) ∂ν ∂P ≤ ENNReal.ofReal C := by
    rw [h_swap]
    simp_rw [hF2_lintegral]
    have h_le := lintegral_mono_ae hC_ofReal
    refine h_le.trans ?_
    simp [measure_univ]
  have h_ae_L2 : ∀ᵐ x ∂P, MemLp (fun w => F w x) 2 ν := by
    have h_lt : (∫⁻ x, ∫⁻ w, ENNReal.ofReal (F w x ^ 2) ∂ν ∂P) < ⊤ := h_swap_le.trans_lt (by simp)
    have h_ae_lt : ∀ᵐ x ∂P, ∫⁻ w, ENNReal.ofReal (F w x ^ 2) ∂ν < ⊤ := by
      exact ae_lt_top (by fun_prop) h_lt.ne
    filter_upwards [h_ae_lt] with x hx
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top
      (by norm_num) (by norm_num) (hF_sec_meas x).aestronglyMeasurable]
    have h_enorm : (fun w => eNorm (F w x) ^ ENNReal.toReal 2) =
      fun w => ENNReal.ofReal (F w x ^ 2) := by
      ext w
      rw [eNorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
      congr 1
      have h2 : ENNReal.toReal 2 = 2 := rfl
      rw [h2, Real.rpow_two, sq_abs]
    rw [h_enorm]
    exact hx
  exact ⟨hF_uncurry_L2, h_swap_le, h_ae_L2⟩

lemma L2_mean_of_L2 {Ω_w Ω_x : Type*} [MeasurableSpace Ω_w] [MeasurableSpace Ω_x]
    (ν : Measure Ω_w) [IsProbabilityMeasure ν] (P : Measure Ω_x) [IsFiniteMeasure P]
    (F : Ω_w → Ω_x → ℝ) (f : Ω_x → ℝ)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_L2 : ∀ w, MemLp (F w) 2 P)
    (hmean : ∀ x, ∫ w, F w x ∂ν = f x)
    {C : ℝ} (hC : ∀ᵐ w ∂ν, ∫ x, F w x ^ 2 ∂P ≤ C) :
    MemLp f 2 P := by
  have ⟨hF_uncurry_L2, h_swap_le, h_ae_L2⟩ := memLp_uncurry_and_ae_memLp ν P F hF_meas hF_L2 hC
  have hF_sec_meas (x : Ω_x) : Measurable (fun w => F w x) := by
    have : (fun w => F w x) = (Function.uncurry F) ∘ (fun w => (w, x)) := rfl
    rw [this]
    exact hF_meas.comp (Measurable.prodMk measurable_id measurable_const)
  have h_convex : ConvexOn ℝ Set.univ (fun y : ℝ => y ^ 2) :=
    Even.convexOn_pow even_two
  have h_jensen_ae : ∀ᵐ x ∂P, (∫ w, F w x ∂ν) ^ 2 ≤ ∫ w, F w x ^ 2 ∂ν := by
    filter_upwards [h_ae_L2] with x hx
    have hfi : Integrable (fun w => F w x) ν := hx.integrable (by norm_num)
    have hgi : Integrable (fun w => (F w x) ^ 2) ν := by
      rw [← memLp_two_iff_integrable_sq (hF_sec_meas x).aestronglyMeasurable]
      exact hx
    have h_le :=
      ConvexOn.map_integral_le h_convex (continuous_pow 2).continuousOn (isClosed_univ)
        (ae_of_all ν (fun _ => Set.mem_univ _)) hfi hgi
    exact h_le
  have hf2_le_F2 : ∀ᵐ x ∂P, (f x) ^ 2 ≤ ∫ w, F w x ^ 2 ∂ν := by
    filter_upwards [h_jensen_ae] with x hx
    rw [← hmean x]
    exact hx
  have hf_meas : AEStronglyMeasurable f P := by
    have hf_eq : f = fun x => ∫ w, F w x ∂ν := by ext x; rw [← hmean x]
    rw [hf_eq]
    have h_int : Integrable (fun x => ∫ w, F w x ∂ν) P :=
      Integrable.integral_prod_right (hF_uncurry_L2.integrable (show (1 : ENNReal) ≤
        2 by norm_num))
    exact h_int.aestronglyMeasurable
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num) (by norm_num) hf_meas]
  have h_enorm : (fun x => eNorm (f x) ^ ENNReal.toReal 2) =
    fun x => ENNReal.ofReal (f x ^ 2) := by
    ext x
    rw [eNorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
    congr 1
    have h2 : ENNReal.toReal 2 = 2 := rfl
    rw [h2, Real.rpow_two, sq_abs]
  rw [h_enorm]
  have h_le := lintegral_mono_ae (μ := P) (by
    filter_upwards [hf2_le_F2] with x hx
    exact ENNReal.ofReal_le_ofReal hx
  )
  refine h_le.trans_lt ?_
  have h_eq : (fun x => ENNReal.ofReal (∫ w, F w x ^ 2 ∂ν)) =ᵐ[P]
      fun x => ∫⁻ w, ENNReal.ofReal (F w x ^ 2) ∂ν := by
    filter_upwards [h_ae_L2] with x hx
    have hgi : Integrable (fun w => (F w x) ^ 2) ν := by
      rw [← memLp_two_iff_integrable_sq (hF_sec_meas x).aestronglyMeasurable]
      exact hx
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all ν (fun _ => sq_nonneg _))]
  rw [lintegral_congr_ae h_eq]
  have h_lt : (∫⁻ x, ∫⁻ w, ENNReal.ofReal (F w x ^ 2) ∂ν ∂P) < ⊤ := h_swap_le.trans_lt (by simp)
  exact h_lt

lemma pointwise_maurey_bound {Ω_w Ω_x : Type*} [MeasurableSpace Ω_w]
    (ν : Measure Ω_w) [IsProbabilityMeasure ν] (F : Ω_w → Ω_x → ℝ) (f : Ω_x → ℝ)
    (x : Ω_x) (hx : MemLp (fun w => F w x) 2 ν)
    (hF_sec_meas : Measurable (fun w => F w x))
    (hmean : ∫ w, F w x ∂ν = f x)
    {k : ℕ} (hk : 0 < k) :
    let μ_prob := Measure.pi (fun _ : Fin k => ν)
    ∫ ω : Fin k → Ω_w, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂μ_prob ≤
      (∫ w, F w x ^ 2 ∂ν) / k := by
  intro μ_prob
  have ⟨hindep, hmap⟩ := iid_pi (k := k) ν (fun w => w) measurable_id
  let V : (Fin k → Ω_w) → ℝ := fun ω => F (ω (⟨0, hk⟩ : Fin k)) x
  have hV_L2 : MemLp V 2 μ_prob := memLp_pi_eval ⟨0, hk⟩ hx
  have hVi_L2 (i : Fin k) : MemLp (fun ω : Fin k → Ω_w => F (ω i) x) 2 μ_prob := memLp_pi_eval i hx
  let h_fam : Fin k → (Fin k → Ω_w) → ℝ := fun i ω => F (ω i) x
  have hVi_indep : iIndepFun (m := fun _ => inferInstance) h_fam μ_prob := by
    have h_comp : h_fam = (fun i => (fun w => F w x) ∘ (fun ω => ω i)) := by ext i ω; rfl
    rw [h_comp]
    refine iIndepFun.comp hindep (fun _ => fun w => F w x) (fun _ => hF_sec_meas)
  have hVi_map (i : Fin k) : Measure.map (fun ω : Fin k → Ω_w => F (ω i) x) μ_prob =
    Measure.map V μ_prob := by
    exact map_pi_eval_eq i ⟨0, hk⟩ hF_sec_meas
  have h_ms := maureySampling hV_L2 hk hVi_L2 hVi_indep hVi_map
  have h_mean_eq : ∫ ω : Fin k → Ω_w, V ω ∂μ_prob = f x := by
    rw [integral_pi_eval ⟨0, hk⟩ hx.aestronglyMeasurable, hmean]
  have h_norm_V : ∫ ω : Fin k → Ω_w, ‖V ω‖ ^ 2 ∂μ_prob = ∫ w, F w x ^ 2 ∂ν := by
    have h_int_eq : ∫ ω : Fin k → Ω_w, ‖V ω‖ ^ 2 ∂μ_prob = ∫ ω : Fin k → Ω_w, V ω ^ 2 ∂μ_prob := by
      congr 1; ext omega; rw [Real.norm_eq_abs, sq_abs]
    rw [h_int_eq]
    exact integral_pi_eval ⟨0, hk⟩ (hF_sec_meas.pow_const 2).aestronglyMeasurable
  have h_eq1 (omega : Fin k → Ω_w) :
      ‖(∫ ω : Fin k → Ω_w, V ω ∂μ_prob) - (1 / k : ℝ) • ∑ i, F (omega i) x‖ ^ 2 =
        (f x - (1 / k : ℝ) * ∑ i, F (omega i) x) ^ 2 := by
    rw [h_mean_eq, smul_eq_mul]
    rw [Real.norm_eq_abs, sq_abs]
  have h_int_eq1 :
      ∫ ω : Fin k → Ω_w, ‖(∫ ω : Fin k → Ω_w, V ω ∂μ_prob) -
          (1 / k : ℝ) • ∑ i, F (ω i) x‖ ^ 2 ∂μ_prob =
        ∫ ω : Fin k → Ω_w, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂μ_prob := by
    congr 1; ext ω; exact h_eq1 ω
  change (∫ ω : Fin k → Ω_w,
      ‖(∫ ω : Fin k → Ω_w, V ω ∂μ_prob) - (1 / k : ℝ) • ∑ i, F (ω i) x‖ ^ 2 ∂μ_prob
        ≤ (∫ ω : Fin k → Ω_w, ‖V ω‖ ^ 2 ∂μ_prob) / k) at h_ms
  rw [h_int_eq1, h_norm_V] at h_ms
  exact h_ms

theorem exists_le_integral_sq_of_mean
    (ν : Measure Ω_w) [IsProbabilityMeasure ν] (P : Measure Ω_x) [IsFiniteMeasure P]
    (F : Ω_w → Ω_x → ℝ) (f : Ω_x → ℝ)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_L2 : ∀ w, MemLp (F w) 2 P)
    (hmean : ∀ x, ∫ w, F w x ∂ν = f x)
    {C : ℝ} (hC : ∀ᵐ w ∂ν, ∫ x, F w x ^ 2 ∂P ≤ C)
    {N : Set Ω_w} (hN : ν N = 0)
    {k : ℕ} (hk : 0 < k) :
    ∃ w : Fin k → Ω_w, (∀ i, w i ∉ N) ∧
      ∫ x, (f x - (1 / k : ℝ) * ∑ i, F (w i) x) ^ 2 ∂P ≤ C / k := by
  let μ_prob := Measure.pi (fun _ : Fin k => ν)
  have hf_L2 : MemLp f 2 P := L2_mean_of_L2 ν P F f hF_meas hF_L2 hmean hC
  have hf_meas : Measurable f := by
    have hf_eq : f = fun x => ∫ w, F w x ∂ν := by ext x; rw [← hmean x]
    rw [hf_eq]
    exact (StronglyMeasurable.integral_prod_left' (μ := ν) hF_meas.stronglyMeasurable).measurable
  have ⟨_, h_swap_le, h_ae_L2⟩ := memLp_uncurry_and_ae_memLp ν P F hF_meas hF_L2 hC
  have hF_sec_meas (x : Ω_x) : Measurable (fun w => F w x) := by
    have : (fun w => F w x) = (Function.uncurry F) ∘ (fun w => (w, x)) := rfl
    rw [this]
    exact hF_meas.comp (Measurable.prodMk measurable_id measurable_const)
  have h_int_P (w : Fin k → Ω_w) :
      Integrable (fun x => (f x - (1 / k : ℝ) * ∑ i, F (w i) x) ^ 2) P := by
    have h_meas : Measurable (fun x => f x - (1 / k : ℝ) * ∑ i, F (w i) x) := by
      have h_sec (i : Fin k) : Measurable (F (w i)) := by
        have : F (w i) = (Function.uncurry F) ∘ (fun x => (w i, x)) := rfl
        rw [this]
        exact hF_meas.comp (Measurable.prodMk measurable_const measurable_id)
      have h_sum_meas : Measurable (fun x => ∑ i, F (w i) x) :=
        Finset.measurable_sum Finset.univ (fun i _ => h_sec i)
      exact hf_meas.sub (measurable_const.mul h_sum_meas)
    rw [← memLp_two_iff_integrable_sq h_meas.aestronglyMeasurable]
    have h_sum : MemLp (fun x => ∑ i, F (w i) x) 2 P := by
      have h_sum_eq : (fun x => ∑ i, F (w i) x) = ∑ i, F (w i) := by ext x; simp
      rw [h_sum_eq]
      exact memLp_finsetSum' Finset.univ (fun i _ => hF_L2 (w i))
    have h_smul : MemLp (fun x => (1 / k : ℝ) * ∑ i, F (w i) x) 2 P := by
      have h_eq : (fun x => (1 / k : ℝ) * ∑ i, F (w i) x) =
        (1 / k : ℝ) • (fun x => ∑ i, F (w i) x) := by ext x; rfl
      rw [h_eq]
      exact h_sum.const_smul _
    exact hf_L2.sub h_smul
  have h_ofReal_eq (w : Fin k → Ω_w) :
      ENNReal.ofReal (∫ x, (f x - (1 / k : ℝ) * ∑ i, F (w i) x) ^ 2 ∂P) =
      ∫⁻ x, ENNReal.ofReal ((f x - (1 / k : ℝ) * ∑ i, F (w i) x) ^ 2) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal (h_int_P w) (ae_of_all P (fun _ => sq_nonneg _))]
  have h_meas_curry : Measurable (fun p : (Fin k → Ω_w) × Ω_x =>
      ENNReal.ofReal ((f p.2 - (1 / k : ℝ) * ∑ i, F (p.1 i) p.2) ^ 2)) := by
    have h1 : Measurable (fun p : (Fin k → Ω_w) × Ω_x => f p.2) := hf_meas.comp measurable_snd
    have h2 (i : Fin k) : Measurable (fun p : (Fin k → Ω_w) × Ω_x => F (p.1 i) p.2) := by
      have : (fun p : (Fin k → Ω_w) × Ω_x => F (p.1 i) p.2) =
        (Function.uncurry F) ∘ (fun p : (Fin k → Ω_w) × Ω_x => (p.1 i, p.2)) := rfl
      rw [this]
      refine hF_meas.comp ?_
      exact Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst) measurable_snd
    have h3 : Measurable (fun p : (Fin k → Ω_w) × Ω_x => ∑ i, F (p.1 i) p.2) :=
      Finset.measurable_sum Finset.univ (fun i _ => h2 i)
    have h4 : Measurable (fun p : (Fin k → Ω_w) × Ω_x =>
        f p.2 - (1 / k : ℝ) * ∑ i, F (p.1 i) p.2) :=
      h1.sub (measurable_const.mul h3)
    exact Measurable.ennreal_ofReal (h4.pow_const 2)
  have h_lintegral_le : ∫⁻ ω : Fin k → Ω_w, ENNReal.ofReal (∫ x,
      (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P) ∂μ_prob ≤ ENNReal.ofReal C / k := by
    simp_rw [h_ofReal_eq]
    rw [lintegral_lintegral_swap h_meas_curry.aemeasurable]
    have h_le : (∫⁻ x, ∫⁻ ω : Fin k → Ω_w,
        ENNReal.ofReal ((f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2)
        ∂μ_prob ∂P) ≤ ∫⁻ x, ENNReal.ofReal ((∫ w, F w x ^ 2 ∂ν) / k) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [h_ae_L2] with x hx
      have h_L2 (i : Fin k) : MemLp (fun ω : Fin k → Ω_w => F (ω i) x) 2 μ_prob :=
        memLp_pi_eval i hx
      have h_int_pointwise : Integrable (fun ω : Fin k → Ω_w =>
          (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2) μ_prob := by
        have h_meas_comp (i : Fin k) : Measurable (fun ω : Fin k → Ω_w => F (ω i) x) :=
          (hF_sec_meas x).comp (measurable_pi_apply i)
        have h_sum_meas : Measurable (fun ω : Fin k → Ω_w => ∑ i, F (ω i) x) := by
          exact Finset.measurable_sum Finset.univ (fun i _ => h_meas_comp i)
        have h_meas : Measurable (fun ω : Fin k → Ω_w => f x - (1 / k : ℝ) * ∑ i, F (ω i) x) := by
          exact measurable_const.sub (measurable_const.mul h_sum_meas)
        rw [← memLp_two_iff_integrable_sq h_meas.aestronglyMeasurable]
        have h_sum : MemLp (fun ω : Fin k → Ω_w => ∑ i, F (ω i) x) 2 μ_prob := by
          have h_eq : (fun ω : Fin k → Ω_w => ∑ i, F (ω i) x) =
          ∑ i : Fin k, (fun ω => F (ω i) x) := by ext ω; simp
          rw [h_eq]
          exact memLp_finsetSum' Finset.univ (fun i _ => h_L2 i)
        have h_smul : MemLp (fun ω : Fin k → Ω_w => (1 / k : ℝ) * ∑ i, F (ω i) x) 2 μ_prob := by
          have h_eq : (fun ω : Fin k → Ω_w => (1 / k : ℝ) * ∑ i, F (ω i) x) =
          (1 / k : ℝ) • (fun ω => ∑ i, F (ω i) x) := by ext ω; rfl
          rw [h_eq]
          exact h_sum.const_smul _
        exact (memLp_const (f x)).sub h_smul
      rw [← ofReal_integral_eq_lintegral_ofReal h_int_pointwise
        (ae_of_all μ_prob (fun _ => sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal
        (pointwise_maurey_bound ν F f x hx (hF_sec_meas x) (hmean x) hk)
    have h_div_eq : (fun x => ENNReal.ofReal ((∫ w, F w x ^ 2 ∂ν) / k)) =
      fun x => (1 / (k : ENNReal)) * ENNReal.ofReal (∫ w, F w x ^ 2 ∂ν) := by
      ext x
      have hk_pos : 0 < (k : ℝ) := by positivity
      rw [ENNReal.ofReal_div_of_pos hk_pos]
      rw [ENNReal.ofReal_natCast]
      rw [div_eq_mul_inv]
      rw [← one_div]
      rw [mul_comm]
    refine h_le.trans ?_
    simp_rw [h_div_eq]
    rw [lintegral_const_mul' (1 / (k : ENNReal)) _ (ENNReal.div_ne_top (by simp) (by positivity))]
    have h_int_eq : (∫⁻ x, ENNReal.ofReal (∫ w, F w x ^ 2 ∂ν) ∂P) =
      ∫⁻ x, ∫⁻ w, ENNReal.ofReal (F w x ^ 2) ∂ν ∂P := by
      apply lintegral_congr_ae
      filter_upwards [h_ae_L2] with x hx
      have hgi : Integrable (fun w => (F w x) ^ 2) ν := by
        rw [← memLp_two_iff_integrable_sq (hF_sec_meas x).aestronglyMeasurable]
        exact hx
      rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all ν (fun _ => sq_nonneg _))]
    rw [h_int_eq]
    have h_le2 : (1 / (k : ENNReal)) * ∫⁻ x, ∫⁻ w, ENNReal.ofReal (F w x ^ 2) ∂ν ∂P ≤
      (1 / (k : ENNReal)) * ENNReal.ofReal C := by
      gcongr
    refine h_le2.trans (le_of_eq ?_)
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
  have h_int_all : Integrable (fun ω : Fin k → Ω_w =>
      ∫ x, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P) μ_prob := by
    constructor
    · have h_meas_joint : AEStronglyMeasurable (fun p : (Fin k → Ω_w) × Ω_x =>
          (f p.2 - (1 / k : ℝ) * ∑ i, F (p.1 i) p.2) ^ 2) (μ_prob.prod P) := by
        have h_meas : Measurable (fun p : (Fin k → Ω_w) × Ω_x =>
            (f p.2 - (1 / k : ℝ) * ∑ i, F (p.1 i) p.2) ^ 2) := by
          have h1 : Measurable (fun p : (Fin k → Ω_w) × Ω_x => f p.2) :=
            hf_meas.comp measurable_snd
          have h2 (i : Fin k) : Measurable (fun p : (Fin k → Ω_w) × Ω_x => F (p.1 i) p.2) := by
            have : (fun p : (Fin k → Ω_w) × Ω_x => F (p.1 i) p.2) =
        (Function.uncurry F) ∘ (fun p : (Fin k → Ω_w) × Ω_x => (p.1 i, p.2)) := rfl
            rw [this]
            refine hF_meas.comp ?_
            exact Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst) measurable_snd
          have h3 : Measurable (fun p : (Fin k → Ω_w) × Ω_x => ∑ i, F (p.1 i) p.2) :=
            Finset.measurable_sum Finset.univ (fun i _ => h2 i)
          have h4 : Measurable (fun p : (Fin k → Ω_w) × Ω_x =>
        f p.2 - (1 / k : ℝ) * ∑ i, F (p.1 i) p.2) :=
            h1.sub (measurable_const.mul h3)
          exact h4.pow_const 2
        exact h_meas.aestronglyMeasurable
      exact h_meas_joint.integral_prod_right'
    · dsimp [HasFiniteIntegral]
      have h_lintegral_eq : (∫⁻ ω : Fin k → Ω_w,
          eNorm (∫ x, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P) ∂μ_prob) =
          ∫⁻ ω : Fin k → Ω_w,
          ENNReal.ofReal (∫ x, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P) ∂μ_prob := by
        congr 1; ext ω
        rw [eNorm_eq_ofReal_abs]
        have : 0 ≤ ∫ x, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P :=
          integral_nonneg (fun x => sq_nonneg _)
        rw [abs_of_nonneg this]
      rw [h_lintegral_eq]
      exact h_lintegral_le.trans_lt (ENNReal.div_lt_top ENNReal.ofReal_ne_top (by simp [hk.ne']))
  let N_bad : Set (Fin k → Ω_w) := { ω | ∃ i, ω i ∈ N }
  have h_null (i : Fin k) : μ_prob ((fun ω : Fin k → Ω_w => ω i) ⁻¹' N) = 0 := by
    obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
    have h_sub : (fun ω : Fin k → Ω_w => ω i) ⁻¹' N ⊆ (fun ω => ω i) ⁻¹' N' :=
      Set.preimage_mono hNN'
    refine measure_mono_null h_sub ?_
    have h_map_eq : μ_prob ((fun ω : Fin k → Ω_w => ω i) ⁻¹' N') =
        Measure.map (fun ω : Fin k → Ω_w => ω i) μ_prob N' := by
      rw [Measure.map_apply (measurable_pi_apply i) hN'm]
    rw [h_map_eq]
    have hmap_i : Measure.map (fun ω : Fin k → Ω_w => ω i) μ_prob = ν := by
      have h_eval : (fun ω : Fin k → Ω_w => ω i) = Function.eval i := rfl
      rw [h_eval, Measure.pi_map_eval]
      simp
    rw [hmap_i, hN'0]
  have hN_bad_null : μ_prob N_bad = 0 := by
    have h_eq : N_bad = ⋃ i, (fun ω : Fin k → Ω_w => ω i) ⁻¹' N := by
      ext ω; dsimp [N_bad]; simp
    rw [h_eq]
    exact measure_iUnion_null (fun i => h_null i)
  obtain ⟨w, hw_bad, hw_le⟩ := exists_notMem_null_le_integral h_int_all hN_bad_null
  refine ⟨w, ?_, ?_⟩
  · intro i
    have : w ∉ N_bad := hw_bad
    simp only [N_bad, Set.mem_ofPred_eq, not_exists] at this
    exact this i
  · have h_int_eq_toReal : ∫ ω : Fin k → Ω_w, ∫ x,
        (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P ∂μ_prob =
        (∫⁻ ω : Fin k → Ω_w, ENNReal.ofReal (∫ x,
          (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P) ∂μ_prob).toReal := by
      have h_int_eq' : ENNReal.ofReal (∫ ω : Fin k → Ω_w, ∫ x,
          (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P ∂μ_prob) =
          ∫⁻ ω : Fin k → Ω_w,
          ENNReal.ofReal (∫ x, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P) ∂μ_prob := by
        refine ofReal_integral_eq_lintegral_ofReal h_int_all (ae_of_all μ_prob ?_)
        intro ω
        exact integral_nonneg (fun x => sq_nonneg (f x - (1 / k : ℝ) * ∑ i, F (ω i) x))
      rw [← h_int_eq']
      rw [ENNReal.toReal_ofReal]
      exact integral_nonneg (fun ω => integral_nonneg
        (fun x => sq_nonneg (f x - (1 / k : ℝ) * ∑ i, F (ω i) x)))
    rw [h_int_eq_toReal] at hw_le
    have h_ae : ∀ᶠ w' in ae ν, 0 ≤ C := by
      filter_upwards [hC] with w' hw'
      have : 0 ≤ ∫ x, F w' x ^ 2 ∂P := integral_nonneg (fun x => sq_nonneg _)
      exact this.trans hw'
    have h_exists := Filter.Eventually.exists (f := ae ν) h_ae
    have hC_nonneg : 0 ≤ C := by
      rcases h_exists with ⟨w', hw'⟩
      exact hw'
    have h_eq : (ENNReal.ofReal C / (k : ENNReal)).toReal = C / k := by
      rw [ENNReal.toReal_div]
      · rw [ENNReal.toReal_ofReal hC_nonneg]
        rw [ENNReal.toReal_natCast]
    have h_le_toReal : (∫⁻ ω, ENNReal.ofReal (∫ x, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P)
        ∂μ_prob).toReal ≤ (ENNReal.ofReal C / (k : ENNReal)).toReal :=
      ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.ofReal_ne_top (by positivity)) h_lintegral_le
    exact hw_le.trans (h_le_toReal.trans (le_of_eq h_eq))

end L2Maurey

end Approximation.Sampling

end

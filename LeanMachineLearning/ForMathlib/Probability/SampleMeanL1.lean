/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.IidCoordinates

/-!
# The `L¹` law of large numbers on finite product spaces

Mathlib states the law of large numbers for a *sequence* of random variables on one probability
space (`ProbabilityTheory.strong_law_Lp`).  Free energies of disordered systems involve instead
the triangular family `x ↦ N⁻¹ ∑ i : Fin N, f (x i)` on the product space `Fin N → α`, a different
space for each `N`.  Since the law of the first `N` coordinates of `infinitePi` is the finite
product measure, the two statements are equivalent.

* `ProbabilityTheory.tendsto_integral_norm_inv_smul_sum_sub`: for an integrable observable `f` with
  values in a Banach space the sample mean over `Fin N → α` converges to `∫ f dμ` in `L¹(μ^⊗N)`;
  `ProbabilityTheory.tendsto_integral_abs_inv_mul_sum_sub` is the real case.
* `ProbabilityTheory.tendsto_integral_norm_inv_card_smul_sum_sub`: the same for products over any
  finite index types, whose number of elements tends to infinity.
* `ProbabilityTheory.tendsto_measureReal_pi_lt_norm_sum_sub`: the weak law of large numbers for
  these products, in a Banach space.
* `ProbabilityTheory.exists_forall_integral_abs_sum_sub_le`: the mean absolute deviation of the sum
  is at most `η N + C`, for every `η > 0` and all `N`.
* `ProbabilityTheory.integral_inv_card_smul_sum_comp_eval`: the sample mean has mean `∫ f dμ`.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sample mean of `f` over independent coordinates with law `μ` has the mean of `f`. -/
theorem integral_inv_card_smul_sum_comp_eval {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : α → E} (hf : Integrable f μ) :
    ∫ x : ι → α, (Fintype.card ι : ℝ)⁻¹ • ∑ i, f (x i) ∂(Measure.pi fun _ => μ) =
      ∫ a, f a ∂μ := by
  rw [integral_smul, integral_finsetSum _ fun i _ => integrable_comp_eval (μ := fun _ => μ) hf]
  simp only [fun i : ι => integral_comp_eval (μ := fun _ : ι => μ) (i := i)
    hf.aestronglyMeasurable, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The `L¹` law of large numbers for a strongly measurable observable; the measurability is
removed in `tendsto_integral_norm_inv_smul_sum_sub`. -/
private theorem tendsto_integral_norm_inv_smul_sum_sub_of_stronglyMeasurable [CompleteSpace E]
    {f : α → E} (hm : StronglyMeasurable f) (hf : Integrable f μ) :
    Tendsto (fun N : ℕ => ∫ x : Fin N → α, ‖(N : ℝ)⁻¹ • ∑ i, f (x i) - ∫ a, f a ∂μ‖
      ∂Measure.pi fun _ => μ) atTop (𝓝 0) := by
  borelize E
  set P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ => μ
  have hev (n : ℕ) : MeasurePreserving (fun ω : ℕ → α => ω n) P μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n
  have hident (n : ℕ) := identDistrib_comp_eval_infinitePi μ hm.measurable n 0
  have hindep : Pairwise (fun i j => (fun ω : ℕ → α => f (ω i)) ⟂ᵢ[P] fun ω => f (ω j)) :=
    fun i j hij => (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => f)
      fun _ => hm.measurable).indepFun hij
  have hlim := strong_law_Lp (p := 1) le_rfl ENNReal.one_ne_top (fun n (ω : ℕ → α) => f (ω n))
    (memLp_one_iff_integrable.2 ((hev 0).integrable_comp_of_integrable hf)) hindep hident
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).congr fun N => ?_
  have hφ : Measurable fun (ω : ℕ → α) (i : Fin N) => ω i := by fun_prop
  have hmap := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ)
    (f := ((↑) : Fin N → ℕ)) Fin.val_injective
  have hmean : ∫ ω, f (ω 0) ∂P = ∫ a, f a ∂μ := by
    rw [← (hev 0).map_eq, integral_map (hev 0).aemeasurable hm.aestronglyMeasurable]
  have hsum : StronglyMeasurable fun x : Fin N → α => (N : ℝ)⁻¹ • ∑ i, f (x i) - ∫ a, f a ∂μ :=
    ((Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      hm.comp_measurable (measurable_pi_apply i)).const_smul _).sub stronglyMeasurable_const
  have hrange (ω : ℕ → α) : ∑ i ∈ range N, f (ω i) = ∑ i : Fin N, f (ω i) :=
    (Fin.sum_univ_eq_sum_range (fun i => f (ω i)) N).symm
  have haesm : AEStronglyMeasurable
      (fun ω : ℕ → α => (N : ℝ)⁻¹ • ∑ i : Fin N, f (ω i) - ∫ a, f a ∂μ) P :=
    (hsum.comp_measurable hφ).aestronglyMeasurable
  simp only [Function.comp_apply, hrange, hmean]
  rw [← Measure.infinitePi_eq_pi, ← hmap,
    integral_map hφ.aemeasurable hsum.norm.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm haesm]
  exact (integral_norm_eq_lintegral_eNorm haesm).symm

/-- **`L¹` law of large numbers on `Fin N → α`**, for observables with values in a Banach space. -/
theorem tendsto_integral_norm_inv_smul_sum_sub [CompleteSpace E] {f : α → E}
    (hf : Integrable f μ) :
    Tendsto (fun N : ℕ => ∫ x : Fin N → α, ‖(N : ℝ)⁻¹ • ∑ i, f (x i) - ∫ a, f a ∂μ‖
      ∂Measure.pi fun _ => μ) atTop (𝓝 0) := by
  refine (tendsto_integral_norm_inv_smul_sum_sub_of_stronglyMeasurable hf.1.stronglyMeasurable_mk
    (hf.congr hf.1.ae_eq_mk)).congr fun N => ?_
  have hae : ∀ᵐ x : Fin N → α ∂Measure.pi fun _ => μ, ∀ i, hf.1.mk f (x i) = f (x i) :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae
      hf.1.ae_eq_mk.symm
  rw [integral_congr_ae hf.1.ae_eq_mk]
  exact integral_congr_ae (hae.mono fun x hx => by simp only [hx])

/-- The `L¹` law of large numbers on `Fin N → α` for real observables. -/
theorem tendsto_integral_abs_inv_mul_sum_sub {f : α → ℝ} (hf : Integrable f μ) :
    Tendsto (fun N : ℕ => ∫ x : Fin N → α, |(N : ℝ)⁻¹ * ∑ i, f (x i) - ∫ a, f a ∂μ|
      ∂Measure.pi fun _ => μ) atTop (𝓝 0) := by
  simpa only [smul_eq_mul, Real.norm_eq_abs] using tendsto_integral_norm_inv_smul_sum_sub hf

/-- **`L¹` law of large numbers on finite products with any index types**: the sample mean over
`ι i → α` converges to the mean in `L¹` if the number of elements of `ι i` tends to infinity. -/
theorem tendsto_integral_norm_inv_card_smul_sum_sub [CompleteSpace E] {T : Type*} {l : Filter T}
    {ι : T → Type*} [∀ i, Fintype (ι i)] {f : α → E} (hf : Integrable f μ)
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => ∫ x : ι i → α, ‖(Fintype.card (ι i) : ℝ)⁻¹ • ∑ j, f (x j) - ∫ a, f a ∂μ‖
      ∂Measure.pi fun _ => μ) l (𝓝 0) := by
  refine ((tendsto_integral_norm_inv_smul_sum_sub hf).comp hcard).congr fun i => ?_
  have hT := measurePreserving_piCongrLeft (fun _ : ι i => μ) (Fintype.equivFin (ι i)).symm
  rw [Function.comp_apply, ← hT.integral_comp']
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [← (Fintype.equivFin (ι i)).symm.sum_comp]
  simp [MeasurableEquiv.coe_piCongrLeft]

/-- **Weak law of large numbers on finite products with any index types**, for observables with
values in a Banach space: the sum of `f (x j)` over `ι i` deviates from `|ι i| • ∫ f dμ` by more
than `ε |ι i|` with probability tending to `0`, if the number of elements of `ι i` tends to
infinity. -/
theorem tendsto_measureReal_pi_lt_norm_sum_sub [CompleteSpace E] {T : Type*} {l : Filter T}
    {ι : T → Type*} [∀ i, Fintype (ι i)] {f : α → E} (hf : Integrable f μ)
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => (Measure.pi fun _ : ι i => μ).real
      {x | ε * Fintype.card (ι i) < ‖∑ j, f (x j) - (Fintype.card (ι i) : ℝ) • ∫ a, f a ∂μ‖})
      l (𝓝 0) := by
  have hlim := (tendsto_integral_norm_inv_card_smul_sum_sub hf hcard).const_mul ε⁻¹
  rw [mul_zero] at hlim
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [hcard.eventually_gt_atTop 0] with i hi
  have hi' : (0 : ℝ) < Fintype.card (ι i) := Nat.cast_pos.2 hi
  have hint : Integrable (fun x : ι i → α => ‖(Fintype.card (ι i) : ℝ)⁻¹ • ∑ j, f (x j) -
      ∫ a, f a ∂μ‖) (Measure.pi fun _ => μ) :=
    (((integrable_finsetSum _ fun j _ => integrable_comp_eval (μ := fun _ : ι i => μ) hf).smul
      (Fintype.card (ι i) : ℝ)⁻¹).sub (integrable_const _)).norm
  rw [inv_mul_eq_div, le_div_iff₀' hε]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) hε.le)
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => norm_nonneg _) hint ε)
  have h1 : ∑ j, f (x j) - (Fintype.card (ι i) : ℝ) • ∫ a, f a ∂μ = (Fintype.card (ι i) : ℝ) •
      ((Fintype.card (ι i) : ℝ)⁻¹ • ∑ j, f (x j) - ∫ a, f a ∂μ) := by
    rw [smul_sub, smul_inv_smul₀ hi'.ne']
  have h2 : ε * Fintype.card (ι i) <
      ‖∑ j, f (x j) - (Fintype.card (ι i) : ℝ) • ∫ a, f a ∂μ‖ := hx
  rw [h1, norm_smul, Real.norm_of_nonneg hi'.le, mul_comm ε] at h2
  exact (lt_of_mul_lt_mul_left h2 hi'.le).le

/-- **The mean absolute deviation of a sum of independent variables is `o(N)`**, as a bound for all
`N`: for every `η > 0` it is at most `η N + C`. -/
theorem exists_forall_integral_abs_sum_sub_le {f : α → ℝ} (hf : Integrable f μ) {η : ℝ}
    (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∫ x : Fin N → α, |∑ i, f (x i) - N * ∫ a, f a ∂μ|
      ∂Measure.pi (fun _ => μ) ≤ η * N + C := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun N => ∫ x : Fin N → α, |∑ i, f (x i) - N * ∫ a, f a ∂μ|
    ∂Measure.pi (fun _ => μ) := ⟨_, rfl⟩
  have ha0 (N : ℕ) : 0 ≤ a N := ha ▸ integral_nonneg fun _ => abs_nonneg _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((tendsto_integral_abs_inv_mul_sum_sub hf).eventually
    (gt_mem_nhds hη)).and (eventually_gt_atTop 0))
  have hC : 0 ≤ ∑ N ∈ range N₀, a N := sum_nonneg fun N _ => ha0 N
  refine ⟨∑ N ∈ range N₀, a N, hC, fun N => ?_⟩
  rw [← congrFun ha N]
  rcases lt_or_ge N N₀ with h | h
  · exact (single_le_sum (fun N _ => ha0 N) (mem_range.2 h)).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨h1, h2⟩ := hN₀ N h
  have h2' : (0 : ℝ) < N := Nat.cast_pos.2 h2
  have e : ∫ x : Fin N → α, |(N : ℝ)⁻¹ * ∑ i, f (x i) - ∫ a, f a ∂μ| ∂Measure.pi (fun _ => μ) =
      (N : ℝ)⁻¹ * a N := by
    rw [ha, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← abs_of_pos (inv_pos.2 h2'), ← abs_mul, abs_of_pos (inv_pos.2 h2'), mul_sub,
      inv_mul_cancel_left₀ h2'.ne']
  rw [e, inv_mul_lt_iff₀ h2'] at h1
  linarith only [h1, hC]

end ProbabilityTheory

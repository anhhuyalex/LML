/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Recovering the trivial subspace in one step

For a multi-index model, the first step of message passing from the uninformed initialisation
averages `E [z | y] ⊗ z` over the samples, where `z` is the preactivation and `y` the label. This
average recovers every direction which is correlated with `z` given the label.

## Main results

* `MultiIndex.integral_inner_condExp_mul_inner`: `E [⟪E [Z | m], u⟫ ⟪Z, v⟫]` is the covariance of
  the conditional expectation.
* `MultiIndex.ae_exists_le_average_inner_condExp_mul_inner`: on a subspace with no direction on
  which `E [Z | m]` vanishes, the overlap after one step is eventually bounded below by a constant,
  almost surely.

## References

* B. Loureiro, habilitation thesis, Theorem 4.2.1 and Definition 4.2.1, after E. Troiani,
  Y. Dandi, L. Defilippis, L. Zdeborová, B. Loureiro and F. Krzakala, *Fundamental computational
  limits of weak learnability in high-dimensional multi-index models*. The proof below is the law
  of large numbers, and needs neither Gaussian inputs nor any regularity of the channel.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped RealInnerProductSpace

namespace MultiIndex

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {m m0 : MeasurableSpace Ω} {P : Measure[m0] Ω} [IsProbabilityMeasure P] {Z : Ω → F}

/-- The correlation of the conditional expectation with the variable itself is the covariance of
the conditional expectation. -/
theorem integral_inner_condExp_mul_inner (hm : m ≤ m0) (hZ : MemLp Z 2 P) (u v : F) :
    ∫ ω, ⟪(P[Z | m]) ω, u⟫ * ⟪Z ω, v⟫ ∂P = ∫ ω, ⟪(P[Z | m]) ω, u⟫ * ⟪(P[Z | m]) ω, v⟫ ∂P := by
  have hH : MemLp (P[Z | m]) 2 P := hZ.condExp one_le_two
  have hcomm : P[fun ω => ⟪Z ω, v⟫|m] =ᵐ[P] fun ω => ⟪(P[Z | m]) ω, v⟫ := by
    have h := ((innerSL ℝ).flip v).comp_condExp_comm (m := m) (hZ.integrable one_le_two)
    simp only [Function.comp_def, ContinuousLinearMap.flip_apply, innerSL_apply_apply] at h
    exact h.symm
  have hu : StronglyMeasurable[m] fun ω => ⟪(P[Z | m]) ω, u⟫ :=
    stronglyMeasurable_condExp.inner stronglyMeasurable_const
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := m) (μ := P) hu
    (g := fun ω => ⟪Z ω, v⟫) ((hH.inner_const u).integrable_mul (hZ.inner_const v))
    ((hZ.inner_const v).integrable one_le_two)
  exact (integral_condExp hm).symm.trans (integral_congr_ae
    (hpull.trans (hcomm.mono fun ω hω => by simp only [Pi.mul_apply, hω])))

/-- The law of large numbers for the correlation of the conditional expectation with the
variable, over independent samples. -/
private theorem ae_tendsto_average_inner_condExp (hm : m ≤ m0) (hZm : Measurable[m0, borel F] Z)
    (hZ : MemLp Z 2 P) (u v : F) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, ⟪(P[Z | m]) (x i), u⟫ * ⟪Z (x i), v⟫)
        atTop (𝓝 (∫ ω, ⟪(P[Z | m]) ω, u⟫ * ⟪(P[Z | m]) ω, v⟫ ∂P)) := by
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  set f := fun ω => ⟪(P[Z | m]) ω, u⟫ * ⟪Z ω, v⟫ with hf
  have hfm : Measurable[m0] f :=
    (((stronglyMeasurable_condExp.mono hm).inner stronglyMeasurable_const).mul
      (hZm.stronglyMeasurable.inner stronglyMeasurable_const)).measurable
  have hfi : Integrable f P :=
    ((hZ.condExp one_le_two).inner_const u).integrable_mul (hZ.inner_const v)
  have hmp (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have hindep := iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => f) fun _ => hfm
  have h := strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ => P) (fun i x => f (x i))
    ((hmp 0).integrable_comp_of_integrable hfi) (fun i j hij => hindep.indepFun hij)
    fun i => (IdentDistrib.mk (hfm.comp (measurable_pi_apply i)).aemeasurable
      (hfm.comp (measurable_pi_apply 0)).aemeasurable
      (((⟨hfm, rfl⟩ : MeasurePreserving f P (P.map f)).comp (hmp i)).map_eq.trans
        ((⟨hfm, rfl⟩ : MeasurePreserving f P (P.map f)).comp (hmp 0)).map_eq.symm))
  have hint : ∫ x, f (x 0) ∂Measure.infinitePi (fun _ : ℕ => P) =
      ∫ ω, ⟪(P[Z | m]) ω, u⟫ * ⟪(P[Z | m]) ω, v⟫ ∂P := by
    rw [← integral_inner_condExp_mul_inner hm hZ u v, ← hf]
    conv_rhs => rw [← (hmp 0).map_eq]
    exact (integral_map (hmp 0).measurable.aemeasurable
      (by rw [(hmp 0).map_eq]; exact hfm.aestronglyMeasurable)).symm
  rw [hint] at h
  filter_upwards [h] with x hx
  simpa only [div_eq_inv_mul] using hx

omit [FiniteDimensional ℝ F] in
/-- A quadratic form in the coordinates of a vector, bounded by the size of its matrix. -/
private theorem abs_sum_mul_mul_le {A : Type*} [Fintype A] (b : OrthonormalBasis A ℝ F)
    (M : A → A → ℝ) (v : F) :
    |∑ a, ∑ a', ⟪b a, v⟫ * ⟪b a', v⟫ * M a a'| ≤ ‖v‖ ^ 2 * ∑ a, ∑ a', |M a a'| := by
  have h (a : A) : |⟪b a, v⟫| ≤ ‖v‖ := by
    simpa only [b.orthonormal.1 a, one_mul] using abs_real_inner_le_norm (b a) v
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a' _ => ?_)
  rw [abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (h a) (h a') (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

omit [FiniteDimensional ℝ F] in
/-- A sum of products of inner products, expanded in an orthonormal basis. -/
private theorem sum_inner_mul_inner_eq {A I : Type*} [Fintype A] (b : OrthonormalBasis A ℝ F)
    (s : Finset I) (c : ℝ) (x y : I → F) (v : F) :
    c * ∑ i ∈ s, ⟪x i, v⟫ * ⟪y i, v⟫ =
      ∑ a, ∑ a', ⟪b a, v⟫ * ⟪b a', v⟫ * (c * ∑ i ∈ s, ⟪x i, b a⟫ * ⟪y i, b a'⟫) := by
  have h (z : F) : ⟪z, v⟫ = ∑ a, ⟪z, b a⟫ * ⟪b a, v⟫ := (b.sum_inner_mul_inner z v).symm
  calc c * ∑ i ∈ s, ⟪x i, v⟫ * ⟪y i, v⟫
      = ∑ i ∈ s, ∑ a, ∑ a', c * (⟪x i, b a⟫ * ⟪b a, v⟫ * (⟪y i, b a'⟫ * ⟪b a', v⟫)) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [h (x i), h (y i), sum_mul_sum, mul_sum]
        exact sum_congr rfl fun a _ => mul_sum _ _ _
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun a' _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun i _ => by ring

/-- A continuous function which is homogeneous of degree two and positive off `0` on a subspace of
a finite dimensional space is bounded below by a multiple of the squared norm. -/
private theorem exists_pos_mul_norm_sq_le (T : Submodule ℝ F) {q : F → ℝ} (hq : Continuous q)
    (hsmul : ∀ (c : ℝ) v, q (c • v) = c ^ 2 * q v) (hpos : ∀ v ∈ T, v ≠ 0 → 0 < q v) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ T, c * ‖v‖ ^ 2 ≤ q v := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have hK : IsCompact ((T : Set F) ∩ Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left T.isClosed_of_finiteDimensional
  have hunit (v : F) (hv : v ∈ T) (h0 : v ≠ 0) :
      ‖v‖⁻¹ • v ∈ (T : Set F) ∩ Metric.sphere 0 1 :=
    ⟨T.smul_mem _ hv, by simp [norm_smul, norm_ne_zero_iff.2 h0]⟩
  obtain ⟨c, hc, hmin⟩ : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ (T : Set F) ∩ Metric.sphere 0 1, c ≤ q w := by
    rcases ((T : Set F) ∩ Metric.sphere 0 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn h hq.continuousOn
    exact ⟨q w, hpos w hw.1 (by rintro rfl; simp at hw), fun _ h => hmin h⟩
  refine ⟨c, hc, fun v hv => ?_⟩
  rcases eq_or_ne v 0 with rfl | h0
  · simpa using (hsmul 0 0).symm.le
  have h := mul_le_mul_of_nonneg_left (hmin _ (hunit v hv h0)) (sq_nonneg ‖v‖)
  rw [hsmul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_pow,
    one_mul, mul_comm] at h
  exact h

/-- **The trivial subspace is recovered in one step** (Theorem 4.2.1). Let `T` contain no nonzero
direction on which `E [Z | m]` vanishes. Then there is `c > 0` such that almost surely, for all
large sample sizes and all `v ∈ T`, the empirical overlap along `v` is at least `c ‖v‖²`. -/
theorem ae_exists_le_average_inner_condExp_mul_inner (hm : m ≤ m0)
    (hZm : Measurable[m0, borel F] Z) (hZ : MemLp Z 2 P) (T : Submodule ℝ F)
    (hT : ∀ v ∈ T, (fun ω => ⟪(P[Z | m]) ω, v⟫) =ᵐ[P] 0 → v = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ᶠ n : ℕ in atTop, ∀ v ∈ T,
      c * ‖v‖ ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ i ∈ range n, ⟪(P[Z | m]) (x i), v⟫ * ⟪Z (x i), v⟫ := by
  set H := P[Z | m]
  have hH : MemLp H 2 P := hZ.condExp one_le_two
  set b := stdOrthonormalBasis ℝ F
  set M := fun a a' => ∫ ω, ⟪H ω, b a⟫ * ⟪H ω, b a'⟫ ∂P
  set q := fun v : F => ∑ a, ∑ a', ⟪b a, v⟫ * ⟪b a', v⟫ * M a a'
  have hq (v : F) : q v = ∫ ω, ⟪H ω, v⟫ ^ 2 ∂P := by
    have hi (a a') : Integrable (fun ω => ⟪b a, v⟫ * ⟪b a', v⟫ * (⟪H ω, b a⟫ * ⟪H ω, b a'⟫)) P :=
      ((hH.inner_const (b a)).integrable_mul (hH.inner_const (b a'))).const_mul _
    simp only [q, M, ← integral_const_mul]
    simp_rw [← integral_finsetSum _ fun a' _ => hi _ a']
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ => hi a a']
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have h := sum_inner_mul_inner_eq b {()} 1 (fun _ => H ω) (fun _ => H ω) v
    simp only [sum_singleton, one_mul, ← sq] at h
    exact h.symm
  obtain ⟨c, hc, hcq⟩ := exists_pos_mul_norm_sq_le T (q := q) (by fun_prop)
    (fun c v => by
      simp only [hq, real_inner_smul_right, mul_pow, integral_const_mul])
    fun v hv h0 => by
      rw [hq]
      refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h => h0 (hT v hv ?_)
      exact ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (hH.inner_const v).integrable_sq).1 h.symm).mono fun ω hω => pow_eq_zero_iff two_ne_zero
          |>.1 hω
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 fun a' =>
    ae_tendsto_average_inner_condExp hm hZm hZ (b a) (b a')] with x hx
  set N := fun (n : ℕ) a a' => (n : ℝ)⁻¹ * ∑ i ∈ range n, ⟪H (x i), b a⟫ * ⟪Z (x i), b a'⟫
  have hd : Tendsto (fun n => ∑ a, ∑ a', |N n a a' - M a a'|) atTop (𝓝 0) := by
    have hx' (a a') : Tendsto (fun n => N n a a') atTop (𝓝 (M a a')) := hx a a'
    have h := tendsto_finsetSum univ fun a _ => tendsto_finsetSum univ fun a' _ =>
      ((hx' a a').sub_const (M a a')).abs
    simpa only [sub_self, abs_zero, sum_const_zero] using h
  filter_upwards [hd.eventually_le_const (half_pos hc)] with n hn v hv
  have h1 := sum_inner_mul_inner_eq b (range n) (n : ℝ)⁻¹ (fun i => H (x i))
    (fun i => Z (x i)) v
  have h2 := abs_sum_mul_mul_le b (fun a a' => N n a a' - M a a') v
  simp only [mul_sub, sum_sub_distrib] at h2
  rw [h1]
  have h3 := (abs_le.1 (h2.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg _)))).1
  have h4 := hcq v hv
  simp only [q] at h4
  linarith

end MultiIndex

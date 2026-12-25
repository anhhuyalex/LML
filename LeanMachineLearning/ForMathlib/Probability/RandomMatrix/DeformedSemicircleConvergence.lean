/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Complex.PasturStability
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.ResolventRow
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.SpectralConvergence

/-!
# The resolvent of a deformed Wigner matrix (Mei, Lecture 24)

Let `x` be a family of independent real variables indexed by the unordered pairs of indices,
`W = (x_{ij} / √N)` the real symmetric matrix they define, and `D` the diagonal matrix with real
entries `d_i`. Off the diagonal the variables are centred, of unit variance and with fourth moment
at most `3 + κ`; on the diagonal their second moment is at most `τ`. No common distribution is
assumed. Put `S = tr (D + W - z)⁻¹ / N` with `η = Im z > 0`. Then `S` satisfies the
self-consistent equation

`S ≈ N⁻¹ ∑ᵢ (d_i - z - S)⁻¹`

with an error of order `N^(-1/2)` in `L¹`, uniformly in `d`. This is the "free probability
heuristics" lemma of Lecture 24, stated there for Gaussian `W` and for the mean of `S`. Hence `S` is
close in `L¹` to the solution of the Pastur equation for the empirical measure of `d` (L. Pastur,
*Theoret. and Math. Phys.* 10 (1972); Anderson, Guionnet and Zeitouni, §5.4).

The row estimate for Wigner matrices applies to each row without change: for row `k`, move `d_k`
into the spectral parameter and each other difference `d_j - d_k` into the law of the diagonal
variable `x_{jj}`, which the row estimate does not constrain.

## Main results

* `ProbabilityTheory.integral_norm_trace_resolvent_diagonal_add_sub_le`: the self-consistent
  equation.
* `ProbabilityTheory.integral_norm_trace_resolvent_diagonal_add_sub_pastur_le`: the distance to the
  solution of the Pastur equation.
-/

@[expose] public section

open TauCeti.Probability

open MeasureTheory Matrix Complex Filter Topology

namespace ProbabilityTheory

/-- The error of the row estimate at the scaling `σ = N^(-1/2)`. -/
private theorem inv_sqrt_mul_sqrt_add_eq {N τ κ : ℝ} (hN : 0 < N) (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (η : ℝ) :
    (√N)⁻¹ * √τ + (√N)⁻¹ ^ 2 * (√((2 + κ) * N) / η + η⁻¹) =
      √(τ / N) + (√((2 + κ) / N) + N⁻¹) / η := by
  have hvar : N⁻¹ * √((2 + κ) * N) = √((2 + κ) / N) := by
    have h : (2 + κ) / N = N⁻¹ ^ 2 * ((2 + κ) * N) := by field_simp
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hN.le)]
  rw [Real.sqrt_div hτ, ← hvar, inv_pow, Real.sq_sqrt hN.le]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ℂ} {ν : Sym2 ι → Measure ℝ}
  [∀ e, IsProbabilityMeasure (ν e)]

omit [Fintype ι] in
/-- The translation of the diagonal coordinates which moves `d_j - d_k` into the variable
`x_{jj}`: it turns `D + σ X - z` into `σ X' - (z - d_k)`. -/
private theorem exists_shift_diagonal_add_sub_smul_eq (d : ι → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (k : ι)
    (z : ℂ) : ∃ c : Sym2 ι → ℝ, (∀ j, c s(k, j) = 0) ∧ ∀ x : Sym2 ι → ℝ,
      diagonal (fun i => (d i : ℂ)) + Matrix.of (fun i j => ((σ * x s(i, j) : ℝ) : ℂ)) - z • 1 =
        Matrix.of (fun i j => ((σ * (x s(i, j) + c s(i, j)) : ℝ) : ℂ)) - (z - d k) • 1 := by
  obtain ⟨c, hc⟩ : ∃ c : Sym2 ι → ℝ, ∀ i j, c s(i, j) = if i = j then (d i - d k) / σ else 0 :=
    ⟨Sym2.lift ⟨fun a b => if a = b then (d a - d k) / σ else 0, fun a b => by
      rcases eq_or_ne a b with rfl | h
      · rfl
      · simp [h, h.symm]⟩, fun _ _ => rfl⟩
  refine ⟨c, fun j => ?_, fun x => ?_⟩
  · rw [hc]
    split_ifs with h
    · simp
    · rfl
  ext i j
  have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  rcases eq_or_ne i j with rfl | h
  · simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_eq, of_apply, Matrix.smul_apply,
      one_apply_eq, smul_eq_mul, mul_one, hc, ite_true]
    push_cast
    field_simp
    ring
  · simp [h, hc]

/-- The diagonal entries of the resolvent of the deformed matrix are measurable. -/
private theorem measurable_resolvent_diagonal_add_apply [Nonempty ι] (d : ι → ℝ)
    {G : (Sym2 ι → ℝ) → Matrix ι ι ℂ}
    (hG : ∀ x, G x = (diagonal (fun i => (d i : ℂ)) + Matrix.of (fun i j =>
      (((√(Fintype.card ι))⁻¹ * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹) (i : ι) :
    Measurable fun x => G x i i := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨b, -, hb⟩ := exists_shift_diagonal_add_sub_smul_eq d
    (inv_ne_zero (Real.sqrt_pos.2 hN).ne') i z
  simp only [hG, hb]
  exact (measurable_resolvent_coord_apply (fun a b => s(a, b))
    (fun _ _ => (√(Fintype.card ι))⁻¹) (z - d i) i i).comp
    (f := fun (x : Sym2 ι → ℝ) e => x e + b e) (by fun_prop)

/-- **A diagonal entry of the resolvent of a deformed Wigner matrix** is close in `L¹` to
`(d_k - z - S)⁻¹`. -/
private theorem integral_norm_resolvent_diagonal_add_apply_sub_le (hz : 0 < z.im)
    (d : ι → ℝ) (k : ι) (h1 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ∂ν e = 0)
    (h2 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 2 ∂ν e = 1)
    (h4 : ∀ e : Sym2 ι, ¬e.IsDiag → MemLp (fun y => y) 4 (ν e))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 4 ∂ν e ≤ 3 + κ)
    (hdiag : MemLp (fun y => y) 2 (ν s(k, k))) {τ : ℝ} (hτ : ∫ y, y ^ 2 ∂ν s(k, k) ≤ τ)
    {σ : ℝ} (hσ : 0 < σ) (hσ2 : (σ : ℂ) ^ 2 = (Fintype.card ι : ℂ)⁻¹)
    {G : (Sym2 ι → ℝ) → Matrix ι ι ℂ}
    (hG : ∀ x, G x = (diagonal (fun i => (d i : ℂ)) +
      Matrix.of (fun i j => ((σ * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹) :
    Integrable (fun x => ‖G x k k - (d k - z - (Fintype.card ι : ℂ)⁻¹ * (G x).trace)⁻¹‖)
        (Measure.pi ν) ∧
      ∫ x, ‖G x k k - (d k - z - (Fintype.card ι : ℂ)⁻¹ * (G x).trace)⁻¹‖ ∂(Measure.pi ν) ≤
        (z.im ^ 2)⁻¹ * (σ * √τ + σ ^ 2 * (√((2 + κ) * Fintype.card ι) / z.im + z.im⁻¹)) := by
  obtain ⟨c, hrow0, heq0⟩ := exists_shift_diagonal_add_sub_smul_eq d hσ.ne' k z
  set ν' : Sym2 ι → Measure ℝ := fun e => (ν e).map (· + c e) with hν'
  have (e : Sym2 ι) : IsProbabilityMeasure (ν' e) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hrow (j : ι) : ν' s(k, j) = ν s(k, j) := by simp [hν', hrow0 j]
  have hmap : (Measure.pi ν).map (fun x e => x e + c e) = Measure.pi ν' :=
    Measure.pi_map_pi (μ := ν) (f := fun e y => y + c e) fun e => by fun_prop
  have hz' : 0 < (z - d k).im := by simpa using hz
  have him : (z - d k).im = z.im := by simp
  have hoff (j : ι) (hj : j ≠ k) : ¬(s(k, j)).IsDiag := fun h => hj (Sym2.mk_isDiag_iff.1 h).symm
  have hle := integral_norm_resolvent_apply_sub_le (ν := ν') (τ := τ) hz' k
    (fun j hj => by rw [hrow]; exact h1 _ (hoff j hj))
    (fun j hj => by rw [hrow]; exact h2 _ (hoff j hj))
    (fun j hj => by rw [hrow]; exact h4 _ (hoff j hj)) hκ
    (fun j hj => by rw [hrow]; exact hmom _ (hoff j hj)) (by rw [hrow]; exact hdiag)
    (by rw [hrow]; exact hτ) (fun _ => σ) (fun _ => (abs_of_pos hσ).le)
  have hint := integrable_norm_resolvent_apply_sub hz' (fun _ => σ) k (Measure.pi ν')
  simp only [← Finset.mul_sum, hσ2, him] at hle hint
  rw [← hmap] at hle hint
  have hc_meas : Measurable fun (x : Sym2 ι → ℝ) e => x e + c e := by fun_prop
  rw [integral_map hc_meas.aemeasurable hint.1] at hle
  have heq (x : Sym2 ι → ℝ) : G x = (Matrix.of (fun i j => ((σ * (x s(i, j) + c s(i, j)) : ℝ) : ℂ))
      - (z - d k) • 1)⁻¹ := by
    rw [hG, heq0]
  have hpt (x : Sym2 ι → ℝ) (w : ℂ) : d k - z - w = -(z - d k) - w := by ring
  have hfun := (integrable_map_measure hint.1 hc_meas.aemeasurable).1 hint
  simp only [Function.comp_def, ← heq] at hfun
  simp only [← heq] at hle
  refine ⟨hfun.congr (.of_forall fun x => ?_), le_of_eq_of_le (integral_congr_ae
    (.of_forall fun x => ?_)) hle⟩
  all_goals simp only [hpt x, Matrix.trace, Matrix.diag_apply]

/-- **The self-consistent equation of a deformed Wigner matrix** (Mei, Lecture 24, "free
probability heuristics"): at the scaling `σ² = 1/N`, the normalised trace `S = tr (D + W - z)⁻¹ / N`
satisfies `E |S - N⁻¹ ∑ᵢ (d_i - z - S)⁻¹| ≤ η⁻² (√(τ/N) + (√((2 + κ)/N) + 1/N) / η)`, uniformly in
the deterministic diagonal matrix `D`. -/
theorem integral_norm_trace_resolvent_diagonal_add_sub_le [Nonempty ι] (hz : 0 < z.im) (d : ι → ℝ)
    (h1 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ∂ν e = 0)
    (h2 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 2 ∂ν e = 1)
    (h4 : ∀ e : Sym2 ι, ¬e.IsDiag → MemLp (fun y => y) 4 (ν e))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 4 ∂ν e ≤ 3 + κ)
    (hdiag : ∀ i : ι, MemLp (fun y => y) 2 (ν s(i, i)))
    {τ : ℝ} (hτ : ∀ i : ι, ∫ y, y ^ 2 ∂ν s(i, i) ≤ τ)
    {G : (Sym2 ι → ℝ) → Matrix ι ι ℂ}
    (hG : ∀ x, G x = (diagonal (fun i => (d i : ℂ)) + Matrix.of (fun i j =>
      (((√(Fintype.card ι))⁻¹ * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹) :
    ∫ x, ‖(Fintype.card ι : ℂ)⁻¹ * (G x).trace - (Fintype.card ι : ℂ)⁻¹ *
          ∑ i, (d i - z - (Fintype.card ι : ℂ)⁻¹ * (G x).trace)⁻¹‖ ∂(Measure.pi ν) ≤
      (z.im ^ 2)⁻¹ * (√(τ / Fintype.card ι) +
        (√((2 + κ) / Fintype.card ι) + (Fintype.card ι : ℝ)⁻¹) / z.im) := by
  set N : ℕ := Fintype.card ι with hNdef
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  set σ : ℝ := (√N)⁻¹ with hσ
  have hσ0 : 0 < σ := inv_pos.2 (Real.sqrt_pos.2 hN)
  have hσ2 : (σ : ℂ) ^ 2 = (N : ℂ)⁻¹ := ofReal_inv_sqrt_natCast_sq N
  set D : ι → (Sym2 ι → ℝ) → ℂ := fun k x => G x k k - (d k - z - (N : ℂ)⁻¹ * (G x).trace)⁻¹
  have hrow (k : ι) := integral_norm_resolvent_diagonal_add_apply_sub_le (ν := ν) hz d k h1 h2 h4
    hκ hmom (hdiag k) (hτ k) hσ0 hσ2 hG
  have hle (x : Sym2 ι → ℝ) : ‖(N : ℂ)⁻¹ * (G x).trace -
      (N : ℂ)⁻¹ * ∑ i, (d i - z - (N : ℂ)⁻¹ * (G x).trace)⁻¹‖ ≤ (N : ℝ)⁻¹ * ∑ k, ‖D k x‖ := by
    rw [← mul_sub, norm_mul, norm_inv, RCLike.norm_natCast, Matrix.trace,
      ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hN.le)
  have hsum : Integrable (fun x => (N : ℝ)⁻¹ * ∑ k, ‖D k x‖) (Measure.pi ν) :=
    (integrable_finsetSum _ fun k _ => (hrow k).1).const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun x => norm_nonneg _) hsum
    (.of_forall hle)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => (hrow k).1]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (hrow k).2)
    (inv_nonneg.2 hN.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ← hNdef, nsmul_eq_mul, inv_mul_cancel_left₀ hN.ne']
  obtain ⟨k⟩ := ‹Nonempty ι›
  rw [inv_sqrt_mul_sqrt_add_eq hN ((integral_nonneg fun y => sq_nonneg _).trans (hτ k)) hκ]

omit [DecidableEq ι] in
/-- The resolvent transform of the empirical measure of `d` at `z + w` is the average of
`(d_i - z - w)⁻¹`. -/
private theorem resolventTransform_empiricalFiniteMeasure_add (d : ι → ℝ) (z w : ℂ) :
    resolventTransform (empiricalFiniteMeasure d : Measure ℝ) (z + w) =
      (Fintype.card ι : ℂ)⁻¹ * ∑ i, (d i - z - w)⁻¹ := by
  rw [resolventTransform_apply, integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Complex.real_smul]
  simp only [Complex.resolvent_real_eq_inv, sub_add_eq_sub_sub, ofReal_inv, ofReal_natCast]

/-- **The deformed semicircle law at finite size**: `S = tr (D + W - z)⁻¹ / N` is close in `L¹` to
the solution `p` of the Pastur equation `p = ∫ (x - z - p)⁻¹ dμ_D(x)` for the empirical measure
`μ_D` of the diagonal of `D`. The constant depends on `μ_D`, `z` and `p` only. -/
theorem integral_norm_trace_resolvent_diagonal_add_sub_pastur_le [Nonempty ι] (hz : 0 < z.im)
    (d : ι → ℝ) {p : ℂ} (hp : IsPasturSolution (empiricalFiniteMeasure d) 1 z p)
    (h1 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ∂ν e = 0)
    (h2 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 2 ∂ν e = 1)
    (h4 : ∀ e : Sym2 ι, ¬e.IsDiag → MemLp (fun y => y) 4 (ν e))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 4 ∂ν e ≤ 3 + κ)
    (hdiag : ∀ i : ι, MemLp (fun y => y) 2 (ν s(i, i)))
    {τ : ℝ} (hτ : ∀ i : ι, ∫ y, y ^ 2 ∂ν s(i, i) ≤ τ)
    {G : (Sym2 ι → ℝ) → Matrix ι ι ℂ}
    (hG : ∀ x, G x = (diagonal (fun i => (d i : ℂ)) + Matrix.of (fun i j =>
      (((√(Fintype.card ι))⁻¹ * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹) :
    ∫ x, ‖(Fintype.card ι : ℂ)⁻¹ * (G x).trace - p‖ ∂(Measure.pi ν) ≤
      (1 + √(∫ t, ‖resolvent (z + p) t‖ ^ 2 ∂(empiricalFiniteMeasure d : Measure ℝ)) / z.im ^ 2) /
          (1 - √(∫ t, ‖resolvent (z + p) t‖ ^ 2 ∂(empiricalFiniteMeasure d : Measure ℝ))) *
        ((z.im ^ 2)⁻¹ * (√(τ / Fintype.card ι) +
          (√((2 + κ) / Fintype.card ι) + (Fintype.card ι : ℝ)⁻¹) / z.im)) := by
  have hmain := integral_norm_trace_resolvent_diagonal_add_sub_le (ν := ν) hz d h1 h2 h4 hκ hmom
    hdiag hτ hG
  set μ : Measure ℝ := (empiricalFiniteMeasure d : Measure ℝ) with hμ
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, ← FiniteMeasure.ennreal_mass, mass_empiricalFiniteMeasure, ENNReal.coe_one]
  set S : (Sym2 ι → ℝ) → ℂ := fun x => (Fintype.card ι : ℂ)⁻¹ * (G x).trace with hS
  have hW (x : Sym2 ι → ℝ) : (diagonal (fun i => (d i : ℂ)) + Matrix.of (fun i j =>
      (((√(Fintype.card ι))⁻¹ * x s(i, j) : ℝ) : ℂ))).IsHermitian :=
    (isHermitian_diagonal_of_self_adjoint _ (funext fun i => conj_ofReal _)).add
      (isHermitian_of_sym2 (fun e => (((√(Fintype.card ι))⁻¹ * x e : ℝ) : ℂ))
        fun _ => conj_ofReal _)
  have hSim (x : Sym2 ι → ℝ) : 0 ≤ (S x).im := by
    simp only [hS, hG]
    rw [← ofReal_natCast, ← ofReal_inv, im_ofReal_mul]
    exact mul_nonneg (by positivity) ((hW x).im_trace_inv_nonneg hz)
  have hSn (x : Sym2 ι → ℝ) : ‖S x‖ ≤ μ.real Set.univ / z.im := by
    have h := (hW x).norm_inv_card_mul_trace_inv_le hz.ne'
    rw [abs_of_pos hz] at h
    simpa only [hS, hG, probReal_univ, one_div] using h
  have hstab (x : Sym2 ι → ℝ) := hp.norm_sub_le hz (hSim x) (hSn x)
  simp only [NNReal.coe_one, ofReal_one, one_mul, probReal_univ, mul_one_div] at hstab
  set c : ℝ := √(∫ t, ‖resolvent (z + p) t‖ ^ 2 ∂μ) with hc
  have hc1 : c < 1 := (Real.sqrt_lt' one_pos).2 (by
    simpa using hp.mul_integral_sq_norm_resolvent_lt_one hz)
  have hC : 0 ≤ (1 + c / z.im ^ 2) / (1 - c) :=
    div_nonneg (by positivity) (sub_nonneg.2 hc1.le)
  have hGm : Measurable S := measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    measurable_resolvent_diagonal_add_apply d hG i)
  have hrhs (x : Sym2 ι → ℝ) : resolventTransform μ (z + S x) =
      (Fintype.card ι : ℂ)⁻¹ * ∑ i, (d i - z - S x)⁻¹ :=
    resolventTransform_empiricalFiniteMeasure_add d z _
  have hint : Integrable (fun x => ‖S x - resolventTransform μ (z + S x)‖) (Measure.pi ν) := by
    simp only [hrhs]
    refine Integrable.of_bound (C := μ.real Set.univ / z.im + z.im⁻¹)
      (by exact (by fun_prop : Measurable _).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add (hSn x) ?_)
    rw [← hrhs]
    refine (norm_resolventTransform_le (by
      have := hSim x; simp only [add_im]; positivity)).trans ?_
    rw [probReal_univ, mul_one, add_im, abs_of_nonneg (add_nonneg hz.le (hSim x))]
    exact inv_anti₀ hz (le_add_of_nonneg_right (hSim x))
  refine (integral_mono_of_nonneg (.of_forall fun x => norm_nonneg _) (hint.const_mul _)
    (.of_forall hstab)).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (integral_congr_ae (.of_forall fun x => ?_))
    hmain) hC
  exact congrArg (fun w => ‖S x - w‖) (hrhs x)

end ProbabilityTheory

end

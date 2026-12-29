/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TendstoIntegralUniform
import LeanMachineLearning.ForMathlib.Probability.Distributions.MarchenkoPasturRidge
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.MarchenkoPasturAlmostSure
public import Mathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeSelfConsistent

/-!
# Ridge regression with an isotropic design in the proportional regime

Let `A` be an `n × d` design with independent standardised entries divided by `√d`, and
`n / d → α`. The variance trace `d⁻¹ Tr ((Aᵀ A + λ)⁻² Aᵀ A)` and the signal-averaged bias
`λ² d⁻¹ Tr ((Aᵀ A + λ)⁻²)` of ridge regression converge almost surely to the formulas (7.15)
and (7.16) of the Loureiro notes.

## Main results

* `LinearRegression.ae_tendsto_ridge_isotropic`: the two limits.
-/

public section

open MeasureTheory Filter Matrix ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder NNReal Topology BoundedContinuousFunction

namespace LinearRegression

private theorem one_sub_ridgeRatio {b s lam : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (hlam : 0 < lam) :
    1 - b * s / (b * s + lam) = lam / (b * s + lam) := by
  have : b * s + lam ≠ 0 := (add_pos_of_nonneg_of_pos (mul_nonneg hb hs) hlam).ne'
  field_simp
  ring

/-- Changing the scale moves `a s / (a s + λ)` by at most the relative change of the scale. -/
private theorem abs_ridgeRatio_sub_le {a α lam s : ℝ} (ha : 0 ≤ a) (hα : 0 < α) (hlam : 0 < lam)
    (hs : 0 ≤ s) : |a * s / (a * s + lam) - α * s / (α * s + lam)| ≤ |a - α| / α := by
  have h1 : 0 < a * s + lam := add_pos_of_nonneg_of_pos (mul_nonneg ha hs) hlam
  have h2 : 0 < α * s + lam := add_pos_of_nonneg_of_pos (mul_nonneg hα.le hs) hlam
  have e : a * s / (a * s + lam) - α * s / (α * s + lam) =
      (a - α) * (s / (α * s + lam) * (lam / (a * s + lam))) := by
    field_simp
    ring
  have h3 : s / (α * s + lam) ≤ α⁻¹ := by
    rw [div_le_iff₀ h2, mul_add, inv_mul_cancel_left₀ hα.ne']
    exact le_add_of_nonneg_right (by positivity)
  have h4 : lam / (a * s + lam) ≤ 1 :=
    (div_le_one h1).2 (le_add_of_nonneg_left (mul_nonneg ha hs))
  rw [e, abs_mul, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul h3 h4 (by positivity) (by positivity)).trans_eq (mul_one _)

/-- The integrals of a function of `a s / (a s + λ)` converge when the measures converge weakly
and the scales `a` converge. -/
private theorem tendsto_integral_comp_ridge {μs : ℕ → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ)) {a : ℕ → ℝ} {α lam : ℝ} (ha : Tendsto a atTop (𝓝 α))
    (ha0 : ∀ k, 0 ≤ a k) (hα : 0 < α) (hlam : 0 < lam) {F : ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun k => ∫ s, F (a k * max s 0 / (a k * max s 0 + lam)) ∂(μs k : Measure ℝ))
      atTop (𝓝 (∫ s, F (α * max s 0 / (α * max s 0 + lam)) ∂(μ : Measure ℝ))) := by
  set φ : ℝ → ℝ → ℝ := fun b s => b * max s 0 / (b * max s 0 + lam) with hφ
  have hpos {b : ℝ} (hb : 0 ≤ b) (s : ℝ) : 0 < b * max s 0 + lam :=
    add_pos_of_nonneg_of_pos (mul_nonneg hb (le_max_right _ _)) hlam
  have hmem {b : ℝ} (hb : 0 ≤ b) (s : ℝ) : φ b s ∈ Set.Icc 0 1 := by
    have h0 : 0 ≤ b * max s 0 := mul_nonneg hb (le_max_right _ _)
    exact ⟨div_nonneg h0 (hpos hb s).le, (div_le_one (hpos hb s)).2 (by linarith)⟩
  have hcont {b : ℝ} (hb : 0 ≤ b) : Continuous fun s => F (φ b s) :=
    hF.comp ((by fun_prop : Continuous fun s => b * max s 0).div (by fun_prop)
      fun s => (hpos hb s).ne')
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF.continuousOn (s := Set.Icc 0 1))
  let g (b : ℝ) (hb : 0 ≤ b) : ℝ →ᵇ ℝ :=
    .ofNormedAddCommGroup _ (hcont hb) C fun s => hC _ (hmem hb s)
  have hφu : TendstoUniformly (fun k => φ (a k)) (φ α) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hr : Tendsto (fun k => |a k - α| / α) atTop (𝓝 0) := by
      simpa using ((ha.sub_const α).abs.div_const α)
    filter_upwards [hr.eventually (gt_mem_nhds hε)] with k hk s
    rw [dist_comm, Real.dist_eq]
    exact (abs_ridgeRatio_sub_le (ha0 k) hα hlam (le_max_right _ _)).trans_lt hk
  have hg : Tendsto (fun k => g (a k) (ha0 k)) atTop (𝓝 (g α hα.le)) := by
    rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous
      (hF.continuousOn (s := Set.Icc (0 : ℝ) 1))
    exact hu.comp_tendstoUniformly (fun k s => hmem (ha0 k) s) (fun s => hmem hα.le s) hφu
  exact FiniteMeasure.tendsto_integral_of_tendsto hμ hg

/-- Convergence of spectral averages of a function of `a e / (a e + λ)` towards the
Marchenko–Pastur integral. -/
private theorem tendsto_average_ridge {d : ℕ → Type*} [∀ k, Fintype (d k)]
    {e : (k : ℕ) → d k → ℝ} (he : ∀ k i, 0 ≤ e k i) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {μ : FiniteMeasure ℝ} (hμ : (μ : Measure ℝ) = marchenkoPastur α.toNNReal⁻¹)
    (hω : Tendsto (fun k => empiricalFiniteMeasure (e k)) atTop (𝓝 μ))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 α)) (ha0 : ∀ k, 0 ≤ a k) {F : ℝ → ℝ} (hF : Continuous F)
    {f : ℝ → ℝ → ℝ} (hf : ∀ b s, 0 ≤ b → 0 ≤ s → F (b * s / (b * s + lam)) = f b s) :
    Tendsto (fun k => (Fintype.card (d k) : ℝ)⁻¹ * ∑ i, f (a k) (e k i)) atTop
      (𝓝 (∫ s, f α s ∂marchenkoPastur α.toNNReal⁻¹)) := by
  have h := tendsto_integral_comp_ridge hω ha ha0 hα hlam hF
  have hlim : ∫ s, F (α * max s 0 / (α * max s 0 + lam)) ∂(μ : Measure ℝ) =
      ∫ s, f α s ∂marchenkoPastur α.toNNReal⁻¹ := by
    rw [hμ]
    refine integral_congr_ae ((ae_mem_Icc_zero_marchenkoPastur _).mono fun s hs => ?_)
    dsimp only
    rw [max_eq_left hs.1, hf α s hα.le hs.1]
  rw [hlim] at h
  refine h.congr fun k => ?_
  have hk : ∫ s, F (a k * max s 0 / (a k * max s 0 + lam))
        ∂(empiricalFiniteMeasure (e k) : Measure ℝ) =
      (Fintype.card (d k) : ℝ)⁻¹ • ∑ i, F (a k * max (e k i) 0 / (a k * max (e k i) 0 + lam)) :=
    integral_empiricalFiniteMeasure_of_measurableSingletonClass _
  rw [hk, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (he k i), hf _ _ (ha0 k) (he k i)]

/-- The traces of ridge regression as sums over the spectrum of a positive semidefinite
matrix. -/
private theorem trace_ridge_eq_sum {d : Type*} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ}
    (hH : H.PosSemidef) {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam) :
    ((a • H + lam • 1)⁻¹ * (a • H + lam • 1)⁻¹).trace =
        ∑ i, ((((a * hH.isHermitian.eigenvalues i + lam) ^ 2)⁻¹ : ℝ) : ℂ) ∧
      ((a • H + lam • 1)⁻¹ * (a • H + lam • 1)⁻¹ * (a • H)).trace =
        ∑ i, ((a * hH.isHermitian.eigenvalues i /
          (a * hH.isHermitian.eigenvalues i + lam) ^ 2 : ℝ) : ℂ) := by
  have hsa : IsSelfAdjoint H := hH.isHermitian
  have hfin : (spectrum ℝ H).Finite := Matrix.finite_real_spectrum
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ H) := hfin.continuousOn f
  have h0 : ∀ x ∈ spectrum ℝ H, a * x + lam ≠ 0 := by
    intro x hx
    rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (add_pos_of_nonneg_of_pos (mul_nonneg ha (hH.eigenvalues_nonneg i)) hlam).ne'
  have haH : a • H = cfc (fun x => a * x) H := (cfc_const_mul_id a H).symm
  have hsum : a • H + lam • 1 = cfc (fun x => a * x + lam) H := by
    rw [cfc_add_const lam (fun x => a * x) H (hc _), ← haH, Algebra.algebraMap_eq_smul_one]
  have hR : (a • H + lam • 1)⁻¹ = cfc (fun x => (a * x + lam)⁻¹) H := by
    refine inv_eq_right_inv ?_
    rw [hsum, ← cfc_mul _ _ H (hc _) (hc _), ← cfc_one ℝ H]
    exact cfc_congr fun x hx => mul_inv_cancel₀ (h0 x hx)
  constructor
  · rw [hR, ← cfc_mul _ _ H (hc _) (hc _), hH.isHermitian.trace_cfc]
    exact Finset.sum_congr rfl fun i _ => by rw [sq, mul_inv]; rfl
  · rw [hR, haH, ← cfc_mul _ _ H (hc _) (hc _), ← cfc_mul _ _ H (hc _) (hc _)]
    rw [hH.isHermitian.trace_cfc]
    have key (t : ℝ) : (a * t + lam)⁻¹ * (a * t + lam)⁻¹ * (a * t) =
        a * t / (a * t + lam) ^ 2 := by
      rw [div_eq_mul_inv, sq, mul_inv, mul_comm]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (key _)

/-- A solution `ν` of `α ν - λ = ν / (1 + ν)` at one penalty is a value of the solution as a
function of the penalty. -/
private theorem exists_ridge_solution_eq {α lam ν : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν)
    (hνeq : α * ν - lam = ν / (1 + ν)) :
    ∃ N : ℝ → ℝ, N lam = ν ∧ (∀ l, 0 < l → 0 < N l) ∧
      ∀ l, 0 < l → α * N l - l = N l / (1 + N l) := by
  have h (l : ℝ) : ∃ x, 0 < l → 0 < x ∧ α * x - l = x / (1 + x) := by
    by_cases hl : 0 < l
    · obtain ⟨x, ⟨hx, hx'⟩, -⟩ := existsUnique_ridge_selfConsistent (μ := Measure.dirac 1)
        (by simp) (integrable_dirac (by simp)) hα hl
      rw [integral_dirac, mul_one_div] at hx'
      exact ⟨x, fun _ => ⟨hx, hx'⟩⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose N hN using h
  exact ⟨N, (eq_of_mul_sub_eq_div_one_add hα hlam (hN lam hlam).1 (hN lam hlam).2).trans
    (eq_of_mul_sub_eq_div_one_add hα hlam hν hνeq).symm, fun l hl => (hN l hl).1,
    fun l hl => (hN l hl).2⟩

variable {d n : ℕ → Type*} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] [∀ k, Fintype (n k)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : (k : ℕ) → Ω → d k × n k → ℝ} {ρ : (k : ℕ) → d k × n k → Measure ℝ}
  [∀ k q, IsProbabilityMeasure (ρ k q)]

/-- The Gram matrix `Aᵀ A` of the design whose transpose has the entries `y (i, j) / √|D|`. -/
local notation "designGram[" D ", " y "]" => ((Fintype.card D : ℝ)⁻¹) •
  (of (fun i j => (y (i, j) : ℂ)) * (of (fun i j => (y (i, j) : ℂ)))ᵀ : Matrix D D ℂ)

/-- **Isotropic ridge regression in the proportional regime** (equations (7.15)–(7.16) of the
Loureiro notes). `Y k` holds the standardised entries of the transposed design,
`designGram[d k, Y k ω]` is the Gram matrix `Aᵀ A` of the design, and `ν` is the positive solution
of `α ν - λ = ν / (1 + ν)`, equation (7.17). -/
theorem ae_tendsto_ridge_isotropic (h1 : ∀ k q, ∫ y, y ∂ρ k q = 0)
    (h2 : ∀ k q, ∫ y, y ^ 2 ∂ρ k q = 1) (h4 : ∀ k q, MemLp (fun y => y) 4 (ρ k q))
    {κ : ℝ} (hmom : ∀ k q, ∫ y, y ^ 4 ∂ρ k q ≤ 3 + κ)
    (hlaw : ∀ k, HasLaw (Y k) (Measure.pi (ρ k)) P) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hsum : ∀ a : ℝ, 0 < a → Summable fun k => Real.exp (-a * Fintype.card (n k)))
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (n k)) atTop (𝓝 α⁻¹))
    {ν : ℝ} (hν : 0 < ν) (hνeq : α * ν - lam = ν / (1 + ν)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k => (lam : ℂ) ^ 2 * ((Fintype.card (d k) : ℂ)⁻¹ *
          ((designGram[d k, Y k ω] + lam • 1)⁻¹ * (designGram[d k, Y k ω] + lam • 1)⁻¹).trace))
          atTop (𝓝 (α * ν ^ 2 / ((1 + ν) ^ 2 * (α - ((1 + ν) ^ 2)⁻¹)) : ℝ)) ∧
        Tendsto (fun k => (Fintype.card (d k) : ℂ)⁻¹ * ((designGram[d k, Y k ω] + lam • 1)⁻¹ *
          (designGram[d k, Y k ω] + lam • 1)⁻¹ * designGram[d k, Y k ω]).trace)
          atTop (𝓝 (((1 + ν) ^ 2)⁻¹ / (α - ((1 + ν) ^ 2)⁻¹) : ℝ)) := by
  obtain ⟨N, rfl, hN, hNeq⟩ := exists_ridge_solution_eq hα hlam hν hνeq
  set a : ℕ → ℝ := fun k => (Fintype.card (n k) : ℝ) / Fintype.card (d k) with hadef
  have ha : Tendsto a atTop (𝓝 α) := by
    simpa [hadef, inv_div] using hratio.inv₀ (inv_ne_zero hα.ne')
  have hcard : ∀ᶠ k in atTop, (Fintype.card (n k) : ℝ) ≠ 0 := by
    filter_upwards [hratio.eventually (lt_mem_nhds (inv_pos.2 hα))] with k hk h0
    simp [h0] at hk
  filter_upwards [ae_tendsto_empiricalFiniteMeasure_marchenkoPastur h1 h2 h4
    (le_max_right κ 0) (fun k q => (hmom k q).trans (by gcongr; exact le_max_left _ _)) hlaw
    (inv_pos.2 (Real.toNNReal_pos.2 hα)) hsum
    (by rwa [NNReal.coe_inv, Real.coe_toNNReal α hα.le])] with ω hω
  choose G hG using fun k => (⟨_, rfl⟩ : ∃ G, G = designGram[d k, Y k ω])
  simp only [← hG]
  set H : (k : ℕ) → Matrix (d k) (d k) ℂ := fun k =>
    (((Fintype.card (n k) : ℝ)⁻¹ : ℝ) : ℂ) • (of (fun i j => (Y k ω (i, j) : ℂ)) *
      (of (fun i j => (Y k ω (i, j) : ℂ)))ᵀ) with hHdef
  have hHp (k : ℕ) : (H k).PosSemidef :=
    posSemidef_smul_mul_transpose_ofReal (by positivity) (Y k ω)
  have hGH : ∀ᶠ k in atTop, G k = a k • H k := by
    filter_upwards [hcard] with k hk
    simp only [hG, hHdef, hadef, Complex.coe_smul, smul_smul]
    congr 1
    field_simp
  have ha0 (k : ℕ) : 0 ≤ a k := by positivity
  have hlim {F : ℝ → ℝ} (hF : Continuous F) {f : ℝ → ℝ → ℝ}
      (hf : ∀ b s, 0 ≤ b → 0 ≤ s → F (b * s / (b * s + lam)) = f b s) :=
    tendsto_average_ridge (e := fun k => (hHp k).isHermitian.eigenvalues)
      (fun k => (hHp k).eigenvalues_nonneg) hα hlam rfl hω ha ha0 hF hf
  constructor
  · have h := hlim (F := fun u => (1 - u) ^ 2) (by fun_prop)
      (f := fun b s => lam ^ 2 * ((b * s + lam) ^ 2)⁻¹)
      (fun b s hb hs => by rw [one_sub_ridgeRatio hb hs hlam, div_pow, div_eq_mul_inv])
    rw [integral_const_mul, sq_mul_integral_inv_sq_mul_add_marchenkoPastur_inv hα hlam hN hNeq]
      at h
    refine (Complex.continuous_ofReal.tendsto _ |>.comp h).congr' ?_
    filter_upwards [hGH] with k hk
    have ht := (trace_ridge_eq_sum (hHp k) (ha0 k) hlam).1
    simp only [Function.comp_apply, hk, ht, ← Finset.mul_sum]
    push_cast
    ring
  · have h := hlim (F := fun u => u * (1 - u) / lam) (by fun_prop)
      (f := fun b s => b * s / (b * s + lam) ^ 2)
      (fun b s hb hs => by rw [one_sub_ridgeRatio hb hs hlam]; field_simp)
    rw [integral_mul_div_sq_mul_add_marchenkoPastur_inv hα hlam hN hNeq] at h
    refine (Complex.continuous_ofReal.tendsto _ |>.comp h).congr' ?_
    filter_upwards [hGH] with k hk
    have ht := (trace_ridge_eq_sum (hHp k) (ha0 k) hlam).2
    simp only [Function.comp_apply, hk, ht]
    push_cast
    ring

end LinearRegression
